/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowth.LipschitzHarmonicExistsEnergy

/-!
# Existence of a nonconstant Lipschitz harmonic function

We prove that an infinite group `G` with a finite generating family `P` of polynomial growth
carries a nonconstant Lipschitz harmonic function for the simple random walk defined by `P`. This
is the first step of B. Kleiner's proof of Gromov's theorem (B. Kleiner, *A new proof of Gromov's
theorem on groups of polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829; see also
Y. Shalom and T. Tao, *A finitary version of Gromov's polynomial growth theorem*, Geom. Funct.
Anal. 20 (2010), 1502–1547, and T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010).

For each `n` the construction of
`MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.exists_approx_harmonic` gives a function `hₙ`
with `|hₙ (x s) - hₙ x| ≤ 2 k`, `|Δhₙ| ≤ 1 / (n + 1)` and `hₙ 1 - hₙ sₙ ≥ 2` for a signed letter
`sₙ`. Normalize `hₙ 1 = 0`, so that `|hₙ x|` is at most `2 k` times the word length of `x`, and
fix a letter `s₀` with `sₙ = s₀` for infinitely many `n`. A cluster point of these functions in
the compact product `∏ₓ [-2 k |x|, 2 k |x|]` (Tychonoff) is Lipschitz, harmonic and has
`h 1 - h s₀ ≥ 2`.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.exists_nonconstant_mem_lipschitzHarmonic`: an infinite
  group of polynomial growth has a nonconstant Lipschitz harmonic function.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Group Filter Topology RandomWalk

variable {G ι : Type*} [Group G]

/-- A cluster point of a map that eventually takes values in a closed set lies in that set. -/
private theorem mem_of_mapClusterPt {X α : Type*} [TopologicalSpace X] {f : Filter α} {u : α → X}
    {a : X} {s : Set X} (ha : MapClusterPt a f u) (hs : IsClosed s) (hu : ∀ᶠ n in f, u n ∈ s) :
    a ∈ s := by
  have : ClusterPt a (𝓟 s) := ClusterPt.mono ha (tendsto_principal.mpr hu)
  rw [← hs.closure_eq]
  exact mem_closure_iff_clusterPt.mpr this

/-- A function whose differences along the edges of the Cayley graph are at most `C` in absolute
value satisfies `|g x - g 1| ≤ C ℓ(x)`, where `ℓ` is the word length. -/
private theorem abs_sub_one_le_mul_wordLength {P : Generators G ι} {g : G → ℝ} {C : ℝ}
    (hg : ∀ x s, |g (x * letter P s) - g x| ≤ C) (x : G) :
    |g x - g 1| ≤ C * P.wordLength x := by
  have hword : ∀ l : List (ι × Bool), ∀ z, |g (z * P.wordProd l) - g z| ≤ C * l.length := by
    intro l
    induction l with
    | nil => intro z; simp [Generators.wordProd_nil]
    | cons s l ih =>
      intro z
      obtain ⟨i, b⟩ := s
      rw [Generators.wordProd_cons, ← mul_assoc]
      have h1 := ih (z * letter P (i, b))
      have h2 := hg z (i, b)
      have h3 := abs_sub_le (g (z * letter P (i, b) * P.wordProd l)) (g (z * letter P (i, b)))
        (g z)
      simp only [List.length_cons]
      push_cast
      change |g (z * letter P (i, b) * P.wordProd l) - g z| ≤ C * (l.length + 1)
      linarith
  obtain ⟨l, hgeo, hl⟩ := P.exists_isGeodesic x
  have := hword l 1
  rw [one_mul, hl] at this
  rw [← hl, hgeo.eq, hl]
  exact this

/-- A generating family of an infinite group is nonempty. -/
private theorem nonempty_of_infinite (P : Generators G ι) [Infinite G] : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨l, -, hl⟩ := P.exists_isGeodesic g
  cases l with
  | nil => exact hg (by rw [← hl, Generators.wordProd_nil])
  | cons s _ => exact isEmptyElim s.1

/-- **Existence of a nonconstant Lipschitz harmonic function.** Let `P` be a finite generating
family of an infinite group `G` of polynomial growth. Then there is a Lipschitz harmonic function
on `G` (for the simple random walk defined by `P`) that is not constant. -/
theorem exists_nonconstant_mem_lipschitzHarmonic {G ι : Type*} [Group G] [Fintype ι]
    (P : Group.Generators G ι) (hP : P.HasPolynomialGrowth) [Infinite G] :
    ∃ f ∈ lipschitzHarmonic P, ∃ x y : G, f x ≠ f y := by
  have := nonempty_of_infinite P
  set C : ℝ := 2 * (Fintype.card (ι × Bool) : ℝ) with hC
  choose s h hlip hlap hgap using fun n : ℕ =>
    exists_approx_harmonic P hP (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  set g : ℕ → G → ℝ := fun n x => h n x - h n 1 with hgdef
  have glip : ∀ n x t, |g n (x * letter P t) - g n x| ≤ C := fun n x t => by
    simp only [hgdef, sub_sub_sub_cancel_right]
    exact hlip n x t
  have glap : ∀ n x, laplacian P (g n) x = laplacian P (h n) x := fun n x => by
    simp only [laplacian, hgdef, sub_sub_sub_cancel_right]
  have ggap : ∀ n, 2 ≤ g n 1 - g n (letter P (s n)) := fun n => by
    simp only [hgdef, sub_sub_sub_cancel_right]
    exact hgap n
  have gbound : ∀ n x, g n x ∈ Set.Icc (-(C * P.wordLength x)) (C * P.wordLength x) :=
    fun n x => by
      have := abs_sub_one_le_mul_wordLength (glip n) x
      simp only [hgdef, sub_self, sub_zero] at this
      exact abs_le.mp this
  obtain ⟨s₀, hs₀⟩ := Finite.exists_infinite_fiber s
  set S : Set ℕ := s ⁻¹' {s₀} with hS
  have hfreq : ∃ᶠ n in atTop, n ∈ S :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hs₀)
  have : (atTop ⊓ 𝓟 S).NeBot := frequently_iff_neBot.mp hfreq
  set Kset : Set (G → ℝ) :=
    Set.pi Set.univ fun x => Set.Icc (-(C * P.wordLength x)) (C * P.wordLength x)
  have hK : IsCompact Kset := isCompact_univ_pi fun x => isCompact_Icc
  obtain ⟨f, -, hf⟩ := hK.exists_mapClusterPt (f := atTop ⊓ 𝓟 S) (u := g)
    (tendsto_principal.mpr (Eventually.of_forall fun n => Set.mem_univ_pi.mpr (gbound n)))
  have hlapcont : ∀ x, Continuous fun φ : G → ℝ => laplacian P φ x := fun x =>
    by unfold laplacian; fun_prop
  refine ⟨f, ⟨?_, C, ?_⟩, 1, letter P s₀, ?_⟩
  · intro x
    have hsmall : ∀ ε > 0, |laplacian P f x| ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine mem_of_mapClusterPt hf (s := {φ | |laplacian P φ x| ≤ ε})
        (isClosed_le ((hlapcont x).abs) continuous_const) ?_
      refine Eventually.filter_mono inf_le_left ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [glap]
      refine (hlap n x).trans ?_
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    by_contra hne
    have hpos : 0 < |laplacian P f x| := abs_pos.mpr hne
    have := hsmall _ (half_pos hpos)
    linarith
  · intro x t
    exact mem_of_mapClusterPt hf (s := {φ | |φ (x * letter P t) - φ x| ≤ C})
      (isClosed_le (by fun_prop) continuous_const)
      (Eventually.of_forall fun n => glip n x t)
  · have h2 : 2 ≤ f 1 - f (letter P s₀) := by
      refine mem_of_mapClusterPt hf (s := {φ | 2 ≤ φ 1 - φ (letter P s₀)})
        (isClosed_le continuous_const (by fun_prop)) ?_
      refine Eventually.filter_mono inf_le_right ?_
      refine eventually_principal.mpr fun n hn => ?_
      have hn' : s n = s₀ := hn
      have := ggap n
      rw [hn'] at this
      exact this
    intro heq
    rw [heq, sub_self] at h2
    norm_num at h2

end MathlibExt.GroupTheory.PolynomialGrowth
