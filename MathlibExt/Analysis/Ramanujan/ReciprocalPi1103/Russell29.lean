/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Guillera's degree-29 level-2 Russell modular polynomial: finite second-order certificate

Source: J. Guillera, "The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials", arXiv:1911.03968v13, Section 4 and Appendix I.

`Pprinted` is a verbatim transcription of the polynomial printed in Appendix I. `P` is the same
polynomial as a list of 136 monomials, and `P_eq_printed` proves the two agree. Everything below
concerns that explicit polynomial only.

* `P_diag`: the factorization of `P(u, u)` stated in Section 4. `P_u₀`: `P(u₀, u₀) = 0` at
  `u₀ = v₀ = 1/19602`.
* `Pu_u₀ … Pvv_u₀`: exact first and second partial derivatives at `(u₀, u₀)`. They are formal
  partials of the monomial list, and `hasDerivAt_evalM` / `hasDerivAt_evalM_snd` prove they are
  the true derivatives. `Pv_u₀_ne_zero`: `P_v(u₀, v₀) ≠ 0`.
* `branch_deriv`, `branch_second`: every branch `v` through `(u₀, u₀)` with `P(u, v(u)) = 0`
  near `u₀` has `v′(u₀) = -1` and, if twice differentiable, `v″(u₀) = 352119040/9801`.
* `implicit_branch` (Mathlib's implicit function theorem): such a `C²` branch exists, and near
  `(u₀, u₀)` it is the whole zero set of `P`.
* `RussellJet`: the data a modular argument must supply (Russell form `u² = αβ`,
  `v² = (1-α)(1-β)`, `P(u, v) = 0`, with `α(u₀) = α₀`, `β(u₀) = β₀`). From it:
  * `RussellJet.first`: `α′₀ = β′₀ = 1/9801`;
  * `RussellJet.second`: `α″₀`, `β″₀` as stated;
  * `RussellJet.mult_u₀`, `RussellJet.mult_deriv`: `m₀ = 1/√29` and `m′₀ = -8824/29` for
    `m = √((1/29) β(1-β)/(α(1-α)) · α′/β′)`;
  * `RussellJet.bridge`: Guillera's Theorem 1 then gives `z₀ = 99⁻⁴`, `b = 52780√2/9801` and
    `a = 2206√2/9801`.
* `exists_russellJet`: the hypotheses are satisfiable (non-vacuity).
* `theorem1_crosscheck`: agreement with the closed formula for `m′₀/α′₀` in Theorem 1.

Not proved here (analytic identification): that `P` is a modular equation, i.e. that the
hypergeometric mirror-map values `α = x₂(q²⁹)`, `β = x₂(q)` satisfy it; that
`F₂(α) = m F₂(β)` with this `m`; Clausen's and Legendre's relations.
-/

@[expose] public section

namespace Guillera1103.Russell29

open Filter Topology

/-- Monomials `(c, i, j)` standing for `c * u ^ i * v ^ j`. -/
def monos : List (ℤ × ℕ × ℕ) := [
    (1, 15, 0),
    (7592191322114338383, 14, 1),
    (-13966622568597353694807, 13, 2),
    (9843439764837190416529735, 12, 3),
    (-88050856195217696119713579, 11, 4),
    (264881102454684464005109883, 10, 5),
    (-339110438936155583303166131, 9, 6),
    (327822432596177883480907299, 8, 7),
    (327822432596177883480907299, 7, 8),
    (-339110438936155583303166131, 6, 9),
    (264881102454684464005109883, 5, 10),
    (-88050856195217696119713579, 4, 11),
    (9843439764837190416529735, 3, 12),
    (-13966622568597353694807, 2, 13),
    (7592191322114338383, 1, 14),
    (1, 0, 15),
    (-15, 14, 0),
    (44151100393296850926, 13, 1),
    (-80115946613390952012885, 12, 2),
    (8651254491779851942902828, 11, 3),
    (-49687685907032270183445927, 10, 4),
    (7325412196773386395291122, 9, 5),
    (912734483936820578936054283, 8, 6),
    (-749739327649930298909414424, 7, 7),
    (912734483936820578936054283, 6, 8),
    (7325412196773386395291122, 5, 9),
    (-49687685907032270183445927, 4, 10),
    (8651254491779851942902828, 3, 11),
    (-80115946613390952012885, 2, 12),
    (44151100393296850926, 1, 13),
    (-15, 0, 14),
    (105, 13, 0),
    (111337818333508248789, 12, 1),
    (-74674720936182298092930, 11, 2),
    (-13575976708893635268568626, 10, 3),
    (175519360241020438387389123, 9, 4),
    (-22578235036725232913012001, 8, 5),
    (685632655975243084716955860, 7, 6),
    (685632655975243084716955860, 6, 7),
    (-22578235036725232913012001, 5, 8),
    (175519360241020438387389123, 4, 9),
    (-13575976708893635268568626, 3, 10),
    (-74674720936182298092930, 2, 11),
    (111337818333508248789, 1, 12),
    (105, 0, 13),
    (-455, 12, 0),
    (159561487140115731244, 11, 1),
    (174695780104364520734642, 10, 2),
    (-11101813741117032499783812, 9, 3),
    (201075954132759831412608055, 8, 4),
    (349154723555304342205053272, 7, 5),
    (120037255935309848803783612, 6, 6),
    (349154723555304342205053272, 5, 7),
    (201075954132759831412608055, 4, 8),
    (-11101813741117032499783812, 3, 9),
    (174695780104364520734642, 2, 10),
    (159561487140115731244, 1, 11),
    (-455, 0, 12),
    (1365, 11, 0),
    (143135164756761661287, 10, 1),
    (283824735558969676013571, 9, 2),
    (2841283696852964184955593, 8, 3),
    (-5667068077333965779571054, 7, 4),
    (191014637062060944039908838, 6, 5),
    (191014637062060944039908838, 5, 6),
    (-5667068077333965779571054, 4, 7),
    (2841283696852964184955593, 3, 8),
    (283824735558969676013571, 2, 9),
    (143135164756761661287, 1, 10),
    (1365, 0, 11),
    (-3003, 10, 0),
    (83485085314001444082, 9, 1),
    (-14149343647392627703263, 8, 2),
    (1959056070055873652195160, 7, 3),
    (-97551625043690470733963622, 6, 4),
    (-46531375515452749172936340, 5, 5),
    (-97551625043690470733963622, 4, 6),
    (1959056070055873652195160, 3, 7),
    (-14149343647392627703263, 2, 8),
    (83485085314001444082, 1, 9),
    (-3003, 0, 10),
    (5005, 9, 0),
    (31881828039654884597, 8, 1),
    (-167490774279805805587756, 7, 2),
    (2819912808713121841341252, 6, 3),
    (-26167312382917423680651674, 5, 4),
    (-26167312382917423680651674, 4, 5),
    (2819912808713121841341252, 3, 6),
    (-167490774279805805587756, 2, 7),
    (31881828039654884597, 1, 8),
    (5005, 0, 9),
    (-6435, 8, 0),
    (7844529197113035240, 7, 1),
    (-30988952407873752960468, 6, 2),
    (3116654341158724299627864, 5, 3),
    (1924699491602248664685678, 4, 4),
    (3116654341158724299627864, 3, 5),
    (-30988952407873752960468, 2, 6),
    (7844529197113035240, 1, 7),
    (-6435, 0, 8),
    (6435, 7, 0),
    (1196071300121674677, 6, 1),
    (20439274318981208511135, 5, 2),
    (712650893196916561319241, 4, 3),
    (712650893196916561319241, 3, 4),
    (20439274318981208511135, 2, 5),
    (1196071300121674677, 1, 6),
    (6435, 0, 7),
    (-5005, 6, 0),
    (105608490494850034, 5, 1),
    (-1295519266509406265411, 4, 2),
    (16061879206164618424444, 3, 3),
    (-1295519266509406265411, 2, 4),
    (105608490494850034, 1, 5),
    (-5005, 0, 6),
    (3003, 5, 0),
    (4830887024610855, 4, 1),
    (14111349703986483150, 3, 2),
    (14111349703986483150, 2, 3),
    (4830887024610855, 1, 4),
    (3003, 0, 5),
    (-1365, 4, 0),
    (94634825344812, 3, 1),
    (-17548052640024318, 2, 2),
    (94634825344812, 1, 3),
    (-1365, 0, 4),
    (455, 3, 0),
    (549304034965, 2, 1),
    (549304034965, 1, 2),
    (455, 0, 3),
    (-105, 2, 0),
    (368941806, 1, 1),
    (-105, 0, 2),
    (15, 1, 0),
    (15, 0, 1),
    (-1, 0, 0)]

/-- Evaluate a monomial list. -/
def evalM {R : Type*} [CommRing R] (L : List (ℤ × ℕ × ℕ)) (u v : R) : R :=
  (L.map fun m => (m.1 : R) * u ^ m.2.1 * v ^ m.2.2).sum

/-- Guillera's Russell modular polynomial `P(u, v)` for level 2 and degree 29. -/
def P {R : Type*} [CommRing R] (u v : R) : R := evalM monos u v

set_option maxHeartbeats 4000000 in
/-- Appendix I of arXiv:1911.03968v13, transcribed verbatim. -/
def Pprinted {R : Type*} [CommRing R] (u v : R) : R :=
  (u^15+v^15) +7592191322114338383*(u^14*v+u*v^14) -13966622568597353694807*(u^13*v^2+u^2*v^13) +9843439764837190416529735*(u^12*v^3+u^3*v^12) -88050856195217696119713579*(u^11*v^4+u^4*v^11) +264881102454684464005109883*(u^10*v^5+u^5*v^10) -339110438936155583303166131*(u^9*v^6+u^6*v^9) +327822432596177883480907299*(u^8*v^7+u^7*v^8) -15*(u^14+v^14) +44151100393296850926*(u^13*v+u*v^13) -80115946613390952012885*(u^12*v^2+u^2*v^12) +8651254491779851942902828*(u^11*v^3+u^3*v^11) -49687685907032270183445927*(u^10*v^4+u^4*v^10) +7325412196773386395291122*(u^9*v^5+u^5*v^9) +912734483936820578936054283*(u^8*v^6+u^6*v^8) -749739327649930298909414424*(u^7*v^7) +105*(u^13+v^13) +111337818333508248789*(u^12*v+u*v^12) -74674720936182298092930*(u^11*v^2+u^2*v^11) -13575976708893635268568626*(u^10*v^3+u^3*v^10) +175519360241020438387389123*(u^9*v^4+u^4*v^9) -22578235036725232913012001*(u^8*v^5+u^5*v^8) +685632655975243084716955860*(u^7*v^6+u^6*v^7) -455*(u^12+v^12) +159561487140115731244*(u^11*v+u*v^11) +174695780104364520734642*(u^10*v^2+u^2*v^10) -11101813741117032499783812*(u^9*v^3+u^3*v^9) +201075954132759831412608055*(u^8*v^4+u^4*v^8) +349154723555304342205053272*(u^7*v^5+u^5*v^7) +120037255935309848803783612*(u^6*v^6) +1365*(u^11+v^11) +143135164756761661287*(u^10*v+u*v^10) +283824735558969676013571*(u^9*v^2+u^2*v^9) +2841283696852964184955593*(u^8*v^3+u^3*v^8) -5667068077333965779571054*(u^7*v^4+u^4*v^7) +191014637062060944039908838*(u^6*v^5+u^5*v^6) -3003*(u^10+v^10) +83485085314001444082*(u^9*v+u*v^9) -14149343647392627703263*(u^8*v^2+u^2*v^8) +1959056070055873652195160*(u^7*v^3+u^3*v^7) -97551625043690470733963622*(u^6*v^4+u^4*v^6) -46531375515452749172936340*(u^5*v^5) +5005*(u^9+v^9) +31881828039654884597*(u^8*v+u*v^8) -167490774279805805587756*(u^7*v^2+u^2*v^7) +2819912808713121841341252*(u^6*v^3+u^3*v^6) -26167312382917423680651674*(u^5*v^4+u^4*v^5) -6435*(u^8+v^8) +7844529197113035240*(u^7*v+u*v^7) -30988952407873752960468*(u^6*v^2+u^2*v^6) +3116654341158724299627864*(u^5*v^3+u^3*v^5) +1924699491602248664685678*(u^4*v^4) +6435*(u^7+v^7) +1196071300121674677*(u^6*v+u*v^6) +20439274318981208511135*(u^5*v^2+u^2*v^5) +712650893196916561319241*(u^4*v^3+u^3*v^4) -5005*(u^6+v^6) +105608490494850034*(u^5*v+u*v^5) -1295519266509406265411*(u^4*v^2+u^2*v^4) +16061879206164618424444*(u^3*v^3) +3003*(u^5+v^5) +4830887024610855*(u^4*v+u*v^4) +14111349703986483150*(u^3*v^2+u^2*v^3) -1365*(u^4+v^4) +94634825344812*(u^3*v+u*v^3) -17548052640024318*(u^2*v^2) +455*(u^3+v^3) +549304034965*(u^2*v+u*v^2) -105*(u^2+v^2) +368941806*(u*v) +15*(u+v) -1

set_option maxHeartbeats 4000000 in
theorem P_eq_printed {R : Type*} [CommRing R] (u v : R) : P u v = Pprinted u v := by
  simp only [P, evalM, monos, Pprinted, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  ring

/-- The diagonal factorization stated in §4. -/
theorem P_diag {R : Type*} [CommRing R] (u : R) :
    P u u = (19602 * u - 1) * (198 * u + 1) ^ 2 * (6 * u + 1) ^ 2 *
      (12996 * u ^ 2 - 3300 * u + 1) ^ 2 * (8664 * u ^ 3 + 13164 * u ^ 2 + 12882 * u + 1) ^ 2 := by
  simp only [P, evalM, monos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring


/-! ### Formal partial derivatives of monomial lists -/

/-- Formal `∂/∂u`. -/
def dU (L : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  L.map fun m => (m.1 * m.2.1, m.2.1 - 1, m.2.2)

/-- Formal `∂/∂v`. -/
def dV (L : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  L.map fun m => (m.1 * m.2.2, m.2.1, m.2.2 - 1)

theorem evalM_cons {R : Type*} [CommRing R] (m : ℤ × ℕ × ℕ) (L : List (ℤ × ℕ × ℕ)) (u v : R) :
    evalM (m :: L) u v = (m.1 : R) * u ^ m.2.1 * v ^ m.2.2 + evalM L u v := by
  simp [evalM]

/-- Chain rule along a curve `y ↦ (y, w y)`: the formal partials are the true partials. -/
theorem hasDerivAt_evalM (L : List (ℤ × ℕ × ℕ)) {w : ℝ → ℝ} {w' x : ℝ}
    (hw : HasDerivAt w w' x) :
    HasDerivAt (fun y => evalM L y (w y))
      (evalM (dU L) x (w x) + evalM (dV L) x (w x) * w') x := by
  induction L with
  | nil => simpa [evalM, dU, dV] using hasDerivAt_const x (0 : ℝ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun y => (c : ℝ) * y ^ i * w y ^ j)
        ((c : ℝ) * (i * x ^ (i - 1)) * w x ^ j + (c : ℝ) * x ^ i * (j * w x ^ (j - 1) * w')) x :=
      ((hasDerivAt_pow i x).const_mul (c : ℝ)).mul (hw.pow j)
    have hf : (fun y => evalM ((c, i, j) :: L) y (w y)) =
        (fun y => (c : ℝ) * y ^ i * w y ^ j) + fun y => evalM L y (w y) := by
      funext y; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hU : dU ((c, i, j) :: L) = (c * i, i - 1, j) :: dU L := rfl
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hU, hV, evalM_cons, evalM_cons]
    push_cast
    ring

theorem contDiff_evalM (L : List (ℤ × ℕ × ℕ)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ => evalM L p.1 p.2) := by
  induction L with
  | nil => simpa [evalM] using (contDiff_const : ContDiff ℝ n fun _ : ℝ × ℝ => (0 : ℝ))
  | cons m L ih =>
    simp only [evalM, List.map_cons, List.sum_cons] at ih ⊢
    exact ((contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)).add ih

/-! ### The CM point `u₀ = v₀ = 1/19602` -/

/-- `u₀ = v₀ = 1/19602`. -/
noncomputable def u₀ : ℝ := 1 / 19602

private theorem P_u₀ : P u₀ u₀ = 0 := by
  rw [P_diag]; norm_num [u₀]

set_option maxHeartbeats 4000000 in
private theorem Pu_u₀ : evalM (dU monos) u₀ u₀ = 2276213437463821360197862916793720792678400000000 / 119749754733610571806887575890296261548632641 := by
  simp only [evalM, dU, monos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

/-- Chain rule in the second variable only. -/
theorem hasDerivAt_evalM_snd (L : List (ℤ × ℕ × ℕ)) (u y : ℝ) :
    HasDerivAt (fun z => evalM L u z) (evalM (dV L) u y) y := by
  induction L with
  | nil => simpa [evalM, dV] using hasDerivAt_const y (0 : ℝ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun z => (c : ℝ) * u ^ i * z ^ j) ((c : ℝ) * u ^ i * (j * y ^ (j - 1))) y :=
      (hasDerivAt_pow j y).const_mul _
    have hf : (fun z => evalM ((c, i, j) :: L) u z) =
        (fun z => (c : ℝ) * u ^ i * z ^ j) + fun z => evalM L u z := by
      funext z; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hV, evalM_cons]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
private theorem Pv_u₀ : evalM (dV monos) u₀ u₀ = (2276213437463821360197862916793720792678400000000 / 119749754733610571806887575890296261548632641 : ℝ) := by
  simp only [evalM, dV, monos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

set_option maxHeartbeats 4000000 in
private theorem Puu_u₀ : evalM (dU (dU monos)) u₀ u₀ = (-21461060469654737681789685565523366917431434936320000000 / 1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dU, monos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

set_option maxHeartbeats 4000000 in
private theorem Pvu_u₀ : evalM (dV (dU monos)) u₀ u₀ = (379287984747775668360393164590979054855547183431680000000 / 1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dU, dV, monos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

set_option maxHeartbeats 4000000 in
private theorem Puv_u₀ : evalM (dU (dV monos)) u₀ u₀ = (379287984747775668360393164590979054855547183431680000000 / 1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dU, dV, monos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

set_option maxHeartbeats 4000000 in
private theorem Pvv_u₀ : evalM (dV (dV monos)) u₀ u₀ = (-21461060469654737681789685565523366917431434936320000000 / 1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dV, monos, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

/-- `P_v(u₀, v₀) ≠ 0`: the implicit function theorem applies. -/
private theorem Pv_u₀_ne_zero : evalM (dV monos) u₀ u₀ ≠ 0 := by rw [Pv_u₀]; norm_num

/-! ### Derivatives of any branch through `(u₀, v₀)` -/

/-- Differentiating `P(u, v(u)) = 0` once, at any point. -/
private theorem deriv_relation (v : ℝ → ℝ) (x v₁ : ℝ) (hv : HasDerivAt v v₁ x)
    (hP : ∀ᶠ y in 𝓝 x, P y (v y) = 0) :
    evalM (dU monos) x (v x) + evalM (dV monos) x (v x) * v₁ = 0 :=
  (hasDerivAt_evalM monos hv).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hP.mono fun _ hy => hy))

/-- `v′(u₀) = -1` for every branch differentiable at `u₀`. -/
private theorem branch_deriv (v : ℝ → ℝ) (v₁ : ℝ) (h₀ : v u₀ = u₀) (hv : HasDerivAt v v₁ u₀)
    (hP : ∀ᶠ u in 𝓝 u₀, P u (v u) = 0) : v₁ = -1 := by
  have h := deriv_relation v u₀ v₁ hv hP
  rw [h₀, Pu_u₀, Pv_u₀] at h
  linear_combination ((2276213437463821360197862916793720792678400000000 / 119749754733610571806887575890296261548632641 : ℝ))⁻¹ * h

/-- `v″(u₀) = 352119040/9801` for every branch twice differentiable at `u₀`. Here `w` is the
derivative of `v` near `u₀`. -/
private theorem branch_second (v w : ℝ → ℝ) (v₂ : ℝ) (h₀ : v u₀ = u₀)
    (hvw : ∀ᶠ u in 𝓝 u₀, HasDerivAt v (w u) u) (hw : HasDerivAt w v₂ u₀)
    (hP : ∀ᶠ u in 𝓝 u₀, P u (v u) = 0) : w u₀ = -1 ∧ v₂ = 352119040 / 9801 := by
  have hw₀ : w u₀ = -1 := branch_deriv v (w u₀) h₀ hvw.self_of_nhds hP
  refine ⟨hw₀, ?_⟩
  have hg : ∀ᶠ u in 𝓝 u₀,
      evalM (dU monos) u (v u) + evalM (dV monos) u (v u) * w u = 0 := by
    filter_upwards [hvw, hP.eventually_nhds] with u hu hPu
    exact deriv_relation v u (w u) hu hPu
  have hv₀ := hvw.self_of_nhds
  have hd := (hasDerivAt_evalM (dU monos) hv₀).add ((hasDerivAt_evalM (dV monos) hv₀).mul hw)
  have h := hd.unique ((hasDerivAt_const u₀ (0 : ℝ)).congr_of_eventuallyEq hg)
  rw [h₀, hw₀, Puu_u₀, Pvu_u₀, Puv_u₀, Pvv_u₀, Pv_u₀] at h
  linear_combination ((2276213437463821360197862916793720792678400000000 / 119749754733610571806887575890296261548632641 : ℝ))⁻¹ * h

/-! ### Existence and local uniqueness of the branch (implicit function theorem) -/

/-- The polynomial as a function on `ℝ × ℝ`. -/
private noncomputable def Pfun (p : ℝ × ℝ) : ℝ := P p.1 p.2

private theorem contDiff_Pfun {n : WithTop ℕ∞} : ContDiff ℝ n Pfun := contDiff_evalM monos

private theorem isInvertible_smulRight_one {c : ℝ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c)
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c⁻¹)
    (fun x => by simp [hc]) (fun x => by simp [hc]), rfl⟩

private theorem isInvertible_partial_v :
    (fderiv ℝ Pfun (u₀, u₀) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  have h1 : HasFDerivAt (fun y => Pfun (u₀, y)) (fderiv ℝ Pfun (u₀, u₀) ∘L .inr ℝ ℝ ℝ) u₀ :=
    ((contDiff_Pfun (n := 1)).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp u₀
      (hasFDerivAt_prodMk_right u₀ u₀)
  have h2 : HasFDerivAt (fun y => Pfun (u₀, y))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (evalM (dV monos) u₀ u₀)) u₀ :=
    (hasDerivAt_evalM_snd monos u₀ u₀).hasFDerivAt
  rw [h1.unique h2]
  exact isInvertible_smulRight_one Pv_u₀_ne_zero

/-- There is a `C²` branch `ψ` with `ψ u₀ = u₀` and `P(u, ψ u) = 0` near `u₀`, and it is the
whole zero set of `P` near `(u₀, u₀)`. Its first two derivatives at `u₀` are `-1` and
`352119040/9801`. -/
private theorem implicit_branch :
    ∃ ψ : ℝ → ℝ, ψ u₀ = u₀ ∧ ContDiffAt ℝ 2 ψ u₀ ∧
      (∀ᶠ u in 𝓝 u₀, P u (ψ u) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, u₀), P p.1 p.2 = 0 ↔ ψ p.1 = p.2) ∧
      HasDerivAt ψ (-1) u₀ ∧
      ∃ w : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, HasDerivAt ψ (w u) u) ∧ HasDerivAt w (352119040 / 9801) u₀ := by
  have cdf : ContDiffAt ℝ 2 Pfun (u₀, u₀) := contDiff_Pfun.contDiffAt
  have hpn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hf0 : Pfun (u₀, u₀) = 0 := P_u₀
  set ψ := cdf.implicitFunction hpn isInvertible_partial_v
  have hψ0 : ψ u₀ = u₀ := cdf.implicitFunction_apply_self hpn isInvertible_partial_v
  have hψP : ∀ᶠ u in 𝓝 u₀, P u (ψ u) = 0 :=
    (cdf.eventually_apply_implicitFunction hpn isInvertible_partial_v).mono fun u hu => by
      rw [hf0] at hu; exact hu
  have hψC : ContDiffAt ℝ 2 ψ u₀ := cdf.contDiffAt_implicitFunction hpn isInvertible_partial_v
  obtain ⟨f', ⟨s, hs, hsd⟩, hf'C⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1) (f := ψ) (x := u₀)).mp (by convert hψC using 1; norm_num)
  set w : ℝ → ℝ := fun u => f' u 1
  have hvw : ∀ᶠ u in 𝓝 u₀, HasDerivAt ψ (w u) u :=
    Filter.mem_of_superset hs fun u hu => (hsd u hu).hasDerivAt
  have hwC : ContDiffAt ℝ 1 w u₀ := hf'C.clm_apply contDiffAt_const
  have hw : HasDerivAt w (deriv w u₀) u₀ :=
    (hwC.differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨hw0, hw2⟩ := branch_second ψ w (deriv w u₀) hψ0 hvw hw hψP
  refine ⟨ψ, hψ0, hψC, hψP, ?_, ?_, w, hvw, ?_⟩
  · filter_upwards [cdf.eventually_apply_eq_iff_implicitFunction hpn isInvertible_partial_v]
      with p hp
    rw [hf0] at hp; exact hp
  · simpa [hw0] using hvw.self_of_nhds
  · simpa [hw2] using hw

/-! ### Propagation through `u² = αβ`, `v² = (1-α)(1-β)` to the multiplier -/

/-- `α₀ = 1/2 - 910√29/9801`. -/
noncomputable def α₀ : ℝ := 1 / 2 - 910 * √29 / 9801

/-- `β₀ = 1/2 + 910√29/9801`. -/
noncomputable def β₀ : ℝ := 1 / 2 + 910 * √29 / 9801

private lemma sq29 : √29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)

private lemma sqrt29_ne : √29 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem α₀_mul_β₀ : α₀ * β₀ = u₀ ^ 2 := by
  unfold α₀ β₀ u₀; linear_combination (-(910 / 9801 : ℝ) ^ 2) * sq29

theorem one_sub_α₀ : 1 - α₀ = β₀ := by unfold α₀ β₀; ring

private theorem z₀_eq : 4 * α₀ * β₀ = 1 / 99 ^ 4 := by
  rw [mul_assoc, α₀_mul_β₀]; norm_num [u₀]

private lemma deriv_eq_of_eventuallyEq {F G : ℝ → ℝ} {F' G' x : ℝ} (hF : HasDerivAt F F' x)
    (hG : HasDerivAt G G' x) (h : ∀ᶠ y in 𝓝 x, F y = G y) : F' = G' :=
  hF.unique (hG.congr_of_eventuallyEq h)

private lemma eventually_deriv_eq {F G F' G' : ℝ → ℝ} {x : ℝ}
    (hF : ∀ᶠ y in 𝓝 x, HasDerivAt F (F' y) y) (hG : ∀ᶠ y in 𝓝 x, HasDerivAt G (G' y) y)
    (h : ∀ᶠ y in 𝓝 x, F y = G y) : ∀ᶠ y in 𝓝 x, F' y = G' y := by
  filter_upwards [hF, hG, h.eventually_nhds] with y h1 h2 h3
  exact deriv_eq_of_eventuallyEq h1 h2 h3

/-- The data a modular (analytic) argument must supply: functions `v, α, β` near `u₀` with
first derivatives `w, a, b` near `u₀` and second derivatives `v₂, a₂, b₂` at `u₀`, satisfying
Russell's form `P(u, v) = 0`, `u² = αβ`, `v² = (1-α)(1-β)` through the CM point. -/
structure RussellJet (v w α β a b : ℝ → ℝ) (v₂ a₂ b₂ : ℝ) : Prop where
  v_u₀ : v u₀ = u₀
  hvw : ∀ᶠ u in 𝓝 u₀, HasDerivAt v (w u) u
  hw : HasDerivAt w v₂ u₀
  hP : ∀ᶠ u in 𝓝 u₀, P u (v u) = 0
  hprod : ∀ᶠ u in 𝓝 u₀, α u * β u = u ^ 2
  hcompl : ∀ᶠ u in 𝓝 u₀, (1 - α u) * (1 - β u) = v u ^ 2
  hαa : ∀ᶠ u in 𝓝 u₀, HasDerivAt α (a u) u
  hβb : ∀ᶠ u in 𝓝 u₀, HasDerivAt β (b u) u
  ha : HasDerivAt a a₂ u₀
  hb : HasDerivAt b b₂ u₀
  α_u₀ : α u₀ = α₀
  β_u₀ : β u₀ = β₀

namespace RussellJet

variable {v w α β a b : ℝ → ℝ} {v₂ a₂ b₂ : ℝ}

lemma hsum (J : RussellJet v w α β a b v₂ a₂ b₂) :
    ∀ᶠ u in 𝓝 u₀, α u + β u = 1 + u ^ 2 - v u ^ 2 := by
  filter_upwards [J.hprod, J.hcompl] with u h1 h2
  linear_combination h1 - h2

lemma hasDerivAt_sq (y : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

/-- First derivative of `u² = αβ`. -/
lemma E1 (J : RussellJet v w α β a b v₂ a₂ b₂) :
    ∀ᶠ u in 𝓝 u₀, a u * β u + α u * b u = 2 * u :=
  eventually_deriv_eq (F := fun u => α u * β u) (G := fun u => u ^ 2)
    (by filter_upwards [J.hαa, J.hβb] with u h1 h2; exact h1.mul h2)
    (Filter.Eventually.of_forall hasDerivAt_sq) J.hprod

/-- First derivative of `α + β = 1 + u² - v²`. -/
lemma E2 (J : RussellJet v w α β a b v₂ a₂ b₂) :
    ∀ᶠ u in 𝓝 u₀, a u + b u = 2 * u - 2 * v u * w u := by
  refine eventually_deriv_eq (F := fun u => α u + β u) (G := fun u => 1 + u ^ 2 - v u ^ 2)
    (by filter_upwards [J.hαa, J.hβb] with u h1 h2; exact h1.add h2) ?_ J.hsum
  filter_upwards [J.hvw] with u h
  exact (((hasDerivAt_sq u).const_add 1).sub (h.pow 2)).congr_deriv (by simp)

/-- `α′(u₀) = β′(u₀) = 1/9801`. -/
theorem first (J : RussellJet v w α β a b v₂ a₂ b₂) : a u₀ = 1 / 9801 ∧ b u₀ = 1 / 9801 := by
  obtain ⟨hw₀, -⟩ := branch_second v w v₂ J.v_u₀ J.hvw J.hw J.hP
  have e1 := J.E1.self_of_nhds
  have e2 := J.E2.self_of_nhds
  rw [J.α_u₀, J.β_u₀] at e1
  rw [J.v_u₀, hw₀] at e2
  unfold α₀ β₀ at e1
  have hu : u₀ = 1 / 19602 := rfl
  have key : 910 / 9801 * √29 * (a u₀ - b u₀) = 0 := by linear_combination e1 - e2 / 2
  have hab : a u₀ = b u₀ := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (mul_ne_zero (by norm_num) sqrt29_ne)
    · linarith
  constructor <;> linarith [hu]

/-- `α″(u₀)` and `β″(u₀)` as stated by Guillera. -/
theorem second (J : RussellJet v w α β a b v₂ a₂ b₂) :
    a₂ = -176059520 / 96059601 + 67432 / 94743 * √29 ∧
      b₂ = -176059520 / 96059601 - 67432 / 94743 * √29 := by
  obtain ⟨hw₀, hv₂⟩ := branch_second v w v₂ J.v_u₀ J.hvw J.hw J.hP
  obtain ⟨ha₀, hb₀⟩ := J.first
  have hα := J.hαa.self_of_nhds
  have hβ := J.hβb.self_of_nhds
  have hv := J.hvw.self_of_nhds
  -- second derivative of `u² = αβ`
  have f1 := deriv_eq_of_eventuallyEq ((J.ha.mul hβ).add (hα.mul J.hb))
    ((hasDerivAt_id u₀).const_mul 2) J.E1
  -- second derivative of `α + β = 1 + u² - v²`
  have f2 := deriv_eq_of_eventuallyEq (J.ha.add J.hb)
    (((hasDerivAt_id u₀).const_mul 2).sub ((hv.const_mul 2).mul J.hw)) J.E2
  rw [J.α_u₀, J.β_u₀, ha₀, hb₀] at f1
  rw [J.v_u₀, hw₀, hv₂] at f2
  unfold α₀ β₀ at f1
  unfold u₀ at f2
  have key : 910 / 9801 * √29 * (a₂ - b₂) = 122726240 / 32019867 := by
    linear_combination f1 - f2 / 2
  have hdiff : a₂ - b₂ = 134864 / 94743 * √29 := by
    linear_combination (9801 / (910 * 29) : ℝ) * √29 * key - ((a₂ - b₂) / 29) * sq29
  constructor
  · linear_combination f2 / 2 + hdiff / 2
  · linear_combination f2 / 2 - hdiff / 2

/-- The multiplier `m = √((1/d) · β(1-β)/(α(1-α)) · α′/β′)` along the branch, `d = 29`. -/
noncomputable def mult (α β a b : ℝ → ℝ) (u : ℝ) : ℝ :=
  √(1 / 29 * (β u * (1 - β u)) / (α u * (1 - α u)) * (a u / b u))

lemma sqrt_inv29 : √(1 / 29 : ℝ) = √29 / 29 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  have := sq29; field_simp; linarith

lemma R₀_val : (1 / 29 * (β₀ * (1 - β₀)) / (α₀ * (1 - α₀)) * (1 / 9801 / (1 / 9801)) : ℝ)
    = 1 / 29 := by
  have hD : α₀ * (1 - α₀) ≠ 0 := by rw [one_sub_α₀, α₀_mul_β₀]; norm_num [u₀]
  rw [show β₀ = 1 - α₀ from one_sub_α₀.symm, sub_sub_cancel, mul_comm (1 - α₀) α₀,
    mul_div_assoc, div_self hD]
  norm_num

/-- `m₀ = 1/√29`. -/
theorem mult_u₀ (J : RussellJet v w α β a b v₂ a₂ b₂) : mult α β a b u₀ = √29 / 29 := by
  obtain ⟨ha₀, hb₀⟩ := J.first
  unfold mult
  rw [J.α_u₀, J.β_u₀, ha₀, hb₀, R₀_val, sqrt_inv29]

/-- The multiplier derivative `m′(u₀) = -8824/29`. -/
theorem mult_deriv (J : RussellJet v w α β a b v₂ a₂ b₂) :
    HasDerivAt (mult α β a b) (-8824 / 29) u₀ := by
  obtain ⟨ha₀, hb₀⟩ := J.first
  obtain ⟨ha₂, hb₂⟩ := J.second
  have hα := J.hαa.self_of_nhds
  have hβ := J.hβb.self_of_nhds
  have hN := hβ.mul (hβ.const_sub 1)
  have hD := hα.mul (hα.const_sub 1)
  have hD0 : α u₀ * (1 - α u₀) ≠ 0 := by
    rw [J.α_u₀, one_sub_α₀, α₀_mul_β₀]; norm_num [u₀]
  have hb0 : b u₀ ≠ 0 := by rw [hb₀]; norm_num
  have hR := ((hN.const_mul (1 / 29 : ℝ)).div hD hD0).mul (J.ha.div J.hb hb0)
  have hR0 : 1 / 29 * (β u₀ * (1 - β u₀)) / (α u₀ * (1 - α u₀)) * (a u₀ / b u₀) ≠ 0 := by
    rw [J.α_u₀, J.β_u₀, ha₀, hb₀, R₀_val]; norm_num
  have hm := hR.sqrt hR0
  refine hm.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [J.α_u₀, J.β_u₀, ha₀, hb₀, R₀_val, sqrt_inv29, ha₂, hb₂]
  unfold α₀ β₀
  have := sq29
  have := sqrt29_ne
  field_simp
  grind

end RussellJet

/-- Guillera's `b` (Theorem 1, `ℓ = 2`, `d = 29`, `m₀ = 1/√29`). -/
private theorem guillera_b : (1 - 2 * α₀) / √2 * (√29 / 29 * 29 + 1 / (√29 / 29)) = 52780 * √2 / 9801 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have := sq29
  have := sqrt29_ne
  unfold α₀
  field_simp
  grind

/-- Guillera's `a = -2 α₀ β₀ (m′₀/α′₀) d/√ℓ`, given `m′₀ = -8824/29` and `α′₀ = 1/9801`. -/
private theorem guillera_a : -2 * α₀ * β₀ * ((-8824 / 29) / (1 / 9801)) * 29 / √2 = 2206 * √2 / 9801 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [mul_assoc (-2) α₀ β₀, α₀_mul_β₀]
  unfold u₀
  field_simp
  linarith

/-- Cross-check against the closed formula for `m′₀/α′₀` in Guillera's Theorem 1. -/
theorem theorem1_crosscheck :
    (1 / 2) * (√29 / 29 + 1 / (29 * (√29 / 29))) * (α₀ - β₀) / (α₀ * β₀) +
      (√29 / 29) / (2 * (1 / 9801)) *
        ((-176059520 / 96059601 + 67432 / 94743 * √29) / (1 / 9801) -
          (-176059520 / 96059601 - 67432 / 94743 * √29) / (1 / 9801)) =
    (-8824 / 29) / (1 / 9801) := by
  rw [α₀_mul_β₀]
  have := sq29
  have := sqrt29_ne
  unfold α₀ β₀ u₀
  field_simp
  grind

namespace RussellJet

variable {v w α β a b : ℝ → ℝ} {v₂ a₂ b₂ : ℝ}

/-- **Bridge.** Any Russell-form jet through the CM point forces Guillera's parameters:
`α′₀ = 1/9801`, `m₀ = 1/√29`, `m′₀ = -8824/29`, hence `z₀ = 99⁻⁴`,
`b = 52780√2/9801` and `a = 2206√2/9801`. -/
theorem bridge (J : RussellJet v w α β a b v₂ a₂ b₂) :
    HasDerivAt α (1 / 9801) u₀ ∧ HasDerivAt β (1 / 9801) u₀ ∧
      mult α β a b u₀ = √29 / 29 ∧ HasDerivAt (mult α β a b) (-8824 / 29) u₀ ∧
      4 * α u₀ * β u₀ = 1 / 99 ^ 4 ∧
      (1 - 2 * α u₀) / √2 * (mult α β a b u₀ * 29 + 1 / mult α β a b u₀) =
        52780 * √2 / 9801 ∧
      -2 * α u₀ * β u₀ * ((-8824 / 29) / (1 / 9801)) * 29 / √2 = 2206 * √2 / 9801 := by
  obtain ⟨ha₀, hb₀⟩ := J.first
  refine ⟨?_, ?_, J.mult_u₀, J.mult_deriv, ?_, ?_, ?_⟩
  · simpa [ha₀] using J.hαa.self_of_nhds
  · simpa [hb₀] using J.hβb.self_of_nhds
  · rw [J.α_u₀, J.β_u₀]; exact z₀_eq
  · rw [J.mult_u₀, J.α_u₀]; exact guillera_b
  · rw [J.α_u₀, J.β_u₀]; exact guillera_a

end RussellJet

/-! ### Non-vacuity: the implicit branch yields a `RussellJet` -/

namespace Witness

/-- `S = α + β = 1 + u² - v²`. -/
private noncomputable def S (ψ : ℝ → ℝ) (u : ℝ) : ℝ := 1 + u ^ 2 - ψ u ^ 2
/-- `S′`. -/
private noncomputable def S' (ψ w : ℝ → ℝ) (u : ℝ) : ℝ := 2 * u - 2 * ψ u * w u
/-- Discriminant `(β - α)² = S² - 4u²`. -/
private noncomputable def Δ (ψ : ℝ → ℝ) (u : ℝ) : ℝ := S ψ u ^ 2 - 4 * u ^ 2
/-- `Δ′`. -/
private noncomputable def Δ' (ψ w : ℝ → ℝ) (u : ℝ) : ℝ := 2 * S ψ u * S' ψ w u - 8 * u
/-- Smaller root. -/
private noncomputable def α (ψ : ℝ → ℝ) (u : ℝ) : ℝ := (S ψ u - √(Δ ψ u)) / 2
/-- Larger root. -/
private noncomputable def β (ψ : ℝ → ℝ) (u : ℝ) : ℝ := (S ψ u + √(Δ ψ u)) / 2
/-- `α′`. -/
private noncomputable def a (ψ w : ℝ → ℝ) (u : ℝ) : ℝ := (S' ψ w u - Δ' ψ w u / (2 * √(Δ ψ u))) / 2
/-- `β′`. -/
private noncomputable def b (ψ w : ℝ → ℝ) (u : ℝ) : ℝ := (S' ψ w u + Δ' ψ w u / (2 * √(Δ ψ u))) / 2

end Witness

open Witness in
/-- The hypotheses of `RussellJet` are satisfiable: the implicit branch of `P` together with
the two roots of `X² - (1 + u² - v²) X + u²` is a Russell jet. -/
theorem exists_russellJet :
    ∃ (v w α β a b : ℝ → ℝ) (v₂ a₂ b₂ : ℝ), RussellJet v w α β a b v₂ a₂ b₂ := by
  obtain ⟨ψ, hψ0, -, hψP, -, hψd, w, hvw, hw⟩ := implicit_branch
  have hS : ∀ᶠ u in 𝓝 u₀, HasDerivAt (S ψ) (S' ψ w u) u := by
    filter_upwards [hvw] with u h
    exact (((RussellJet.hasDerivAt_sq u).const_add 1).sub (h.pow 2)).congr_deriv
      (by simp [S'])
  have hΔ : ∀ᶠ u in 𝓝 u₀, HasDerivAt (Δ ψ) (Δ' ψ w u) u := by
    filter_upwards [hS] with u h
    exact ((h.pow 2).sub ((RussellJet.hasDerivAt_sq u).const_mul 4)).congr_deriv
      (by simp [Δ']; ring)
  have hΔ0 : Δ ψ u₀ = (1820 * √29 / 9801) ^ 2 := by
    simp only [Δ, S, hψ0]
    rw [div_pow, mul_pow, sq29]; unfold u₀; norm_num
  have hΔpos : 0 < Δ ψ u₀ := by rw [hΔ0]; positivity
  have hΔev : ∀ᶠ u in 𝓝 u₀, 0 < Δ ψ u :=
    (hΔ.self_of_nhds).continuousAt.eventually (lt_mem_nhds hΔpos)
  have hsq0 : √(Δ ψ u₀) = 1820 * √29 / 9801 := by
    rw [hΔ0, Real.sqrt_sq (by positivity)]
  have hS0 : S ψ u₀ = 1 := by simp only [S, hψ0]; ring
  -- second-order data at `u₀`
  have hψ1 := hvw.self_of_nhds
  have hS'd : HasDerivAt (S' ψ w) _ u₀ :=
    ((hasDerivAt_id' u₀).const_mul 2).sub ((hψ1.const_mul 2).mul hw)
  have hΔ'd : HasDerivAt (Δ' ψ w) _ u₀ :=
    (((hS.self_of_nhds).const_mul 2).mul hS'd).sub ((hasDerivAt_id' u₀).const_mul 8)
  have hr : HasDerivAt (fun u => √(Δ ψ u)) _ u₀ := (hΔ.self_of_nhds).sqrt hΔpos.ne'
  have hr0 : 2 * √(Δ ψ u₀) ≠ 0 := by rw [hsq0]; have := sqrt29_ne; positivity
  have ha : HasDerivAt (a ψ w) _ u₀ := (hS'd.sub (hΔ'd.div (hr.const_mul 2) hr0)).div_const 2
  have hb : HasDerivAt (b ψ w) _ u₀ := (hS'd.add (hΔ'd.div (hr.const_mul 2) hr0)).div_const 2
  refine ⟨ψ, w, α ψ, β ψ, a ψ w, b ψ w, _, _, _,
    { v_u₀ := hψ0, hvw := hvw, hw := hw, hP := hψP,
      hprod := ?_, hcompl := ?_, hαa := ?_, hβb := ?_, ha := ha, hb := hb,
      α_u₀ := ?_, β_u₀ := ?_ }⟩
  · filter_upwards [hΔev] with u h
    have := Real.sq_sqrt h.le
    simp only [α, β, Δ] at this ⊢
    linear_combination (-1 / 4 : ℝ) * this
  · filter_upwards [hΔev] with u h
    have := Real.sq_sqrt h.le
    simp only [α, β, Δ, S] at this ⊢
    linear_combination (-1 / 4 : ℝ) * this
  · filter_upwards [hS, hΔ, hΔev] with u h1 h2 h3
    exact (h1.sub (h2.sqrt h3.ne')).div_const 2
  · filter_upwards [hS, hΔ, hΔev] with u h1 h2 h3
    exact (h1.add (h2.sqrt h3.ne')).div_const 2
  · simp only [α, hS0, hsq0, α₀]; ring
  · simp only [β, hS0, hsq0, β₀]; ring

end Guillera1103.Russell29
