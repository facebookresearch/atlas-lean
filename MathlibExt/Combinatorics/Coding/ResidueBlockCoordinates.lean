/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# Derivative and evaluation coordinates on polynomial remainder blocks

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(2)–(4), pp. 109–110. The exercise asks to
identify its finite-field residue code with ordinary, derivative and folded evaluations for
designated moduli. Here explicit invertible changes of coordinates are constructed and their
block distances compared.
-/

namespace MathlibExt.Combinatorics.Coding.ResidueBlock

open Polynomial Finset

variable {F : Type*} [Field F] {m : ℕ}

private noncomputable def shift (α : F) (m : ℕ) : degreeLT F m ≃ₗ[F] degreeLT F m where
  toFun p := ⟨taylor α p.val, mem_degreeLT.mpr (by
    simpa only [degree_taylor] using mem_degreeLT.mp p.property)⟩
  invFun p := ⟨taylor (-α) p.val, mem_degreeLT.mpr (by
    simpa only [degree_taylor] using mem_degreeLT.mp p.property)⟩
  left_inv _ := Subtype.ext (by simp [taylor_taylor])
  right_inv _ := Subtype.ext (by simp [taylor_taylor])
  map_add' _ _ := Subtype.ext (map_add (taylor α) _ _)
  map_smul' r p := Subtype.ext ((taylor α).map_smul r p.val)

private noncomputable def scale (h : ∀ i : Fin m, (i.val.factorial : F) ≠ 0) :
    (Fin m → F) ≃ₗ[F] (Fin m → F) where
  toFun u i := u i * (i.val.factorial : F)
  invFun u i := u i / (i.val.factorial : F)
  left_inv _ := funext (fun i ↦ mul_div_cancel_right₀ _ (h i))
  right_inv _ := funext (fun i ↦ div_mul_cancel₀ _ (h i))
  map_add' _ _ := funext (fun _ ↦ add_mul ..)
  map_smul' _ _ := funext (fun _ ↦ mul_assoc ..)

/-- **Ordinary derivative coordinates for a repeated point.** Fix a field $F$, a point
$α∈F$ and a natural block length $m$. Suppose $j!$ is nonzero in $F$ for each $0≤j<m$.
The degree-below-$m$ representatives of residues modulo $(X-α)^m$ are linearly equivalent
to $F^m$: coordinate $j$ is the ordinary $j$-th derivative evaluated at $α$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(3), p. 110. The exercise asks for an
appropriate derivative-block labeling over the finite field. Here ordinary derivative
evaluations give a linear equivalence over any field when the required factorials are
invertible.
-/
public noncomputable def jetEquiv (α : F) (h : ∀ i : Fin m, (i.val.factorial : F) ≠ 0) :
    degreeLT F m ≃ₗ[F] (Fin m → F) :=
  ((shift α m).trans (degreeLTEquiv F m)).trans (scale h)

private lemma deriv_value (f : F[X]) (α : F) (j : ℕ) :
    ((derivative^[j]) f).eval α = (taylor α f).coeff j * (j.factorial : F) := by
  rw [← factorial_smul_hasseDeriv, taylor_coeff]
  change (j.factorial • hasseDeriv j f).eval α = _
  rw [eval_smul, nsmul_eq_mul, mul_comm]

private lemma coeff_remainder (f : F[X]) (α : F) (j : Fin m) :
    (taylor α (f %ₘ (X - C α) ^ m)).coeff j.val = (taylor α f).coeff j.val := by
  have hd : (X - C α) ^ m ∣ f - f %ₘ (X - C α) ^ m := by
    refine ⟨f /ₘ (X - C α) ^ m, ?_⟩
    rw [modByMonic_eq_sub_mul_div]; abel
  have he := X_pow_dvd_iff.mp (X_sub_C_pow_dvd_iff.mp hd) j.val j.isLt
  change (taylor α (f - f %ₘ (X - C α) ^ m)).coeff j.val = 0 at he
  rw [map_sub, coeff_sub, sub_eq_zero] at he
  exact he.symm

/-- **Repeated-node remainder block.** For a polynomial $f$ over a field, a point $α$ and
block length $m$, take its canonical degree-below-$m$ remainder modulo $(X-α)^m$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(3), p. 110. The exercise chooses repeated-root
moduli (X−α)^m in its finite-field construction. Here the block is the canonical degree-below-m
polynomial representative, defined over a field. -/
@[expose] public noncomputable def jetRemainder (f : F[X]) (α : F) (m : ℕ) : degreeLT F m := by
  refine ⟨f %ₘ (X - C α) ^ m, mem_degreeLT.mpr ?_⟩
  have hd : ((X - C α) ^ m).degree = ↑m := by rw [degree_pow, degree_X_sub_C, nsmul_one]
  exact (degree_modByMonic_lt f ((monic_X_sub_C α).pow m)).trans_eq hd

/-- **Taylor coefficients and both directions of the jet change.** Over a field, let $α$ be
a point, $m$ a natural number and $j!$ nonzero for all $j<m$. For any polynomial $f$, let
$r$ be its remainder modulo $(X-α)^m$. The coefficient of $X^j$ in $r(X+α)$ is
$f^{(j)}(α)/j!$, and the jet coordinates of $r$ are exactly the first $m$ ordinary derivatives
of $f$ at $α$, starting with $f$ itself. A tuple $u$ represents the polynomial
$\sum_{j<m}(u_j/j!)(X-α)^j$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(3), p. 110. The exercise asks for a
correspondence without specifying the map. Here Taylor coefficients are f⁽ʲ⁾(α)/j!, and summing
the divided jet coordinates against powers of X−α gives the inverse when all j! for j<m are
nonzero. -/
public theorem jet_coordinates (α : F) (h : ∀ i : Fin m, (i.val.factorial : F) ≠ 0) (f : F[X]) :
    let r := f %ₘ (X - C α) ^ m
    (∀ j : Fin m, (taylor α r).coeff j.val = ((derivative^[j.val]) f).eval α / j.val.factorial) ∧
      (jetEquiv α h (jetRemainder f α m) = fun j ↦ ((derivative^[j.val]) f).eval α) ∧
      ∀ u : Fin m → F, ((jetEquiv α h).symm u).val =
        ∑ j, C (u j / (j.val.factorial : F)) * (X - C α) ^ j.val := by
  intro r
  refine ⟨fun j ↦ ?_, funext fun j ↦ ?_, fun u ↦ ?_⟩
  · rw [deriv_value, mul_div_cancel_right₀ _ (h j)]
    exact coeff_remainder f α j
  · change (taylor α r).coeff j.val * _ = _
    rw [deriv_value, show r = _ from rfl, coeff_remainder]
  · change taylor (-α) (∑ j : Fin m, monomial j.val (u j / (j.val.factorial : F))) = _
    simp only [map_sum, taylor_monomial, C_neg, sub_eq_add_neg]

/-- **Split evaluation coordinates.** Fix a field $F$ and $m$ distinct points $b_i$ indexed
by $0≤i<m$. Evaluating the degree-below-$m$ representative at the $b_i$ is a linear
bijection onto $F^m$; its inverse is Lagrange interpolation at those points.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(2),(4), pp. 109–110. The book asks about linear
moduli and products for finite-field geometric blocks. Here the coordinate change at arbitrary
distinct nodes is a linear bijection with explicit Lagrange inverse. -/
@[expose] public noncomputable def splitEquiv (b : Fin m → F) (hb : Function.Injective b) :
    degreeLT F m ≃ₗ[F] (Fin m → F) where
  toFun f i := f.val.eval (b i)
  invFun u := ⟨Lagrange.interpolate univ b u, mem_degreeLT.mpr (by
    simpa only [card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := univ) u hb.injOn)⟩
  left_inv f := Subtype.ext (Lagrange.eq_interpolate hb.injOn
    (by simpa only [card_univ, Fintype.card_fin] using mem_degreeLT.mp f.property)).symm
  right_inv u := funext (fun i ↦ Lagrange.eval_interpolate_at_node u hb.injOn (mem_univ i))
  map_add' _ _ := funext (fun _ ↦ eval_add)
  map_smul' _ _ := funext (fun _ ↦ eval_smul ..)

/-- **Split-node remainder block.** For a polynomial $f$ over a field and a family of $m$
field elements $b_i$, take the canonical remainder modulo $\prod_i(X-b_i)$, of degree below $m$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(2),(4), pp. 109–110. The exercise chooses a
linear modulus or a product at geometric nodes. Here a remainder block is defined for a product
over any field-node family. -/
@[expose] public noncomputable def splitRemainder (f : F[X]) (b : Fin m → F) : degreeLT F m := by
  refine ⟨f %ₘ Lagrange.nodal univ b, mem_degreeLT.mpr ?_⟩
  simpa only [Lagrange.degree_nodal, card_univ, Fintype.card_fin] using
    degree_modByMonic_lt f (Lagrange.nodal_monic (s := univ) (v := b))

/-- **Evaluations of a split remainder.** Over a field let $b_0,\ldots,b_{m-1}$ be distinct
nodes, with the family empty if $m=0$. For any polynomial $f$, its remainder $r$ modulo
$\prod_i(X-b_i)$ maps to the tuple $f(b_i)$; interpolating those values recovers $r$.
In particular one node gives ordinary evaluation, and a block of distinct geometric nodes
gives the folded evaluation tuple.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(2),(4), pp. 109–110. The exercise asks to
recover RS and folded RS as particular residue codes. Here evaluation at arbitrary distinct
roots preserves the original values, and interpolation recovers the canonical remainder. -/
public theorem split_coordinates (b : Fin m → F) (hb : Function.Injective b) (f : F[X]) :
    let r := f %ₘ Lagrange.nodal univ b
    splitEquiv b hb (splitRemainder f b) = (fun i ↦ f.eval (b i)) ∧
      r = Lagrange.interpolate univ b (fun i ↦ f.eval (b i)) := by
  intro r
  have he (i : Fin m) : r.eval (b i) = f.eval (b i) := by
    simp only [r, modByMonic_eq_sub_mul_div, eval_sub, eval_mul,
      Lagrange.eval_nodal_at_node (mem_univ i), zero_mul, sub_zero]
  refine ⟨_root_.funext he, ?_⟩
  exact Lagrange.eq_interpolate_of_eval_eq _ hb.injOn
    (by rw [card_univ, Fintype.card_fin]; exact mem_degreeLT.mp (splitRemainder f b).property)
    (fun i _ ↦ he i)

/-- **Factorials below the characteristic.** In a field $F$ of characteristic $p$, if the
natural block length satisfies $m≤p$, then every factorial $j!$ for $0≤j<m$ is nonzero in $F$.
Thus the ordinary derivative coordinate change works up to and including length $p$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(3), p. 110. The exercise asks for the
derivative-code correspondence. Here factorial nonvanishing is proved for j<m≤p in
characteristic p, so the explicit ordinary-jet map also works at m=p. -/
public theorem jet_factorials_ne_zero (F : Type*) [Field F] {p m : ℕ} [CharP F p] (hm : m ≤ p)
    (i : Fin m) : (i.val.factorial : F) ≠ 0 := by
  suffices h : ∀ j < p, (j.factorial : F) ≠ 0 from h _ (i.isLt.trans_le hm)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (Nat.lt_of_succ_lt hj))
    exact fun hz ↦ (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj)
      ((CharP.cast_eq_zero_iff F p _).mp hz)

/-- **Block Hamming distance in derivative coordinates.** Over a field $F$ with decidable
equality, let $α_i$ be $n$ block centers and let $j!$ be nonzero in $F$ for $0≤j<m$. For
polynomials $f,g$, the number of blocks at which their remainders modulo $(X-α_i)^m$ differ
is exactly the number of centers where their length-$m$ ordinary derivative tuples differ.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(3), p. 110. The exercise asks for compatible
derivative labels. Here their invertibility under the factorial condition proves exact equality
of block Hamming distances; it is not a comparison of individual scalar coordinates. -/
public theorem jet_block_distance [DecidableEq F] {n : ℕ} (α : Fin n → F)
    (h : ∀ j : Fin m, (j.val.factorial : F) ≠ 0) (f g : F[X]) :
    hammingDist (fun i (j : Fin m) ↦ ((derivative^[j.val]) f).eval (α i))
      (fun i (j : Fin m) ↦ ((derivative^[j.val]) g).eval (α i)) =
      hammingDist (fun i ↦ jetRemainder f (α i) m) (fun i ↦ jetRemainder g (α i) m) := by
  simpa only [(jet_coordinates _ h _).2.1] using
    hammingDist_comp (fun i ↦ jetEquiv (α i) h) (x := fun i ↦ jetRemainder f (α i) m)
      (y := fun i ↦ jetRemainder g (α i) m) (fun i ↦ (jetEquiv (α i) h).injective)

/-- **Block Hamming distance at split nodes.** Over a field $F$ with decidable equality,
choose $n$ blocks of $m$ nodes, distinct within each block. For any polynomials $f,g$, the
number of blocks on which their evaluation tuples differ equals the number on which their
remainders differ modulo the product of that block's linear factors.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.21(2),(4), pp. 109–110. The exercise asks for the
scalar and geometric-node identifications. Here exact equality of block distances follows for
any collection of blocks having distinct nodes within each block. -/
public theorem split_block_distance [DecidableEq F] {n : ℕ} (b : Fin n → Fin m → F)
    (hb : ∀ i, Function.Injective (b i)) (f g : F[X]) :
    hammingDist (fun i j ↦ f.eval (b i j)) (fun i j ↦ g.eval (b i j)) =
      hammingDist (fun i ↦ splitRemainder f (b i)) (fun i ↦ splitRemainder g (b i)) := by
  simpa only [(split_coordinates _ _ _).1] using
    hammingDist_comp (fun i ↦ splitEquiv (b i) (hb i)) (x := fun i ↦ splitRemainder f (b i))
      (y := fun i ↦ splitRemainder g (b i)) (fun i ↦ (splitEquiv (b i) (hb i)).injective)

end MathlibExt.Combinatorics.Coding.ResidueBlock
