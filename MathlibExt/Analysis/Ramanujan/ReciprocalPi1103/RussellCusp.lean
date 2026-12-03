/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Russell29
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellCuspGeneric

/-!
# Local algebraic cusp parametrization of Guillera's degree-29 Russell polynomial

Concrete instance of `cusp_germ_of_split` for the polynomial `P` of `Russell29` (Appendix I of
arXiv:1911.03968v13, with `u² = α β`, `v² = (1 - α)(1 - β)`).

* `P_split`: `P u v = (v - 1)¹⁵ + u · Pr u v` exactly, so `P(0, 1 - t) = (-t)¹⁵` exactly.
* `Pr_zero_one`, `hasDerivAt_P_u`: `P_u(0, 1) = 2⁶⁹` exactly.
* `russell_cuspData`, `russell_cusp_param`: analytic `h`, `b` near `t = 0` with `h 0 = 2⁻⁶⁹`,
  `b 0 = 2`, `P(t¹⁵ h, 1 - t) = 0`, `β = t b`, `α = t²⁹ h² / b`,
  `b = (s + √(s² - 4 t²⁸ h²)) / 2`, `s = 2 - t + t²⁹ h²`.
* `russell_cusp_germ`: an analytic `A` near `β = 0` with `A 0 = 0`,
  `P(√(A β · β), √((1 - A β)(1 - β))) = 0` and `0 < A β < 1` for small `β > 0`, and
  `A β / β²⁹ → 64⁻²⁸`.
-/

@[expose] public section

open Filter Topology

namespace Guillera1103.RussellCusp

open Guillera1103.Russell29 (P Pprinted P_eq_printed)

set_option maxHeartbeats 4000000 in
/-- `(P(u, v) - P(0, v)) / u`, written out; `P_split` checks it against `P`. -/
private def Pr (u v : ℝ) : ℝ :=
    u ^ 14
    + 7592191322114338383 * u ^ 13 * v
    - 13966622568597353694807 * u ^ 12 * v ^ 2
    + 9843439764837190416529735 * u ^ 11 * v ^ 3
    - 88050856195217696119713579 * u ^ 10 * v ^ 4
    + 264881102454684464005109883 * u ^ 9 * v ^ 5
    - 339110438936155583303166131 * u ^ 8 * v ^ 6
    + 327822432596177883480907299 * u ^ 7 * v ^ 7
    + 327822432596177883480907299 * u ^ 6 * v ^ 8
    - 339110438936155583303166131 * u ^ 5 * v ^ 9
    + 264881102454684464005109883 * u ^ 4 * v ^ 10
    - 88050856195217696119713579 * u ^ 3 * v ^ 11
    + 9843439764837190416529735 * u ^ 2 * v ^ 12
    - 13966622568597353694807 * u * v ^ 13
    + 7592191322114338383 * v ^ 14
    - 15 * u ^ 13
    + 44151100393296850926 * u ^ 12 * v
    - 80115946613390952012885 * u ^ 11 * v ^ 2
    + 8651254491779851942902828 * u ^ 10 * v ^ 3
    - 49687685907032270183445927 * u ^ 9 * v ^ 4
    + 7325412196773386395291122 * u ^ 8 * v ^ 5
    + 912734483936820578936054283 * u ^ 7 * v ^ 6
    - 749739327649930298909414424 * u ^ 6 * v ^ 7
    + 912734483936820578936054283 * u ^ 5 * v ^ 8
    + 7325412196773386395291122 * u ^ 4 * v ^ 9
    - 49687685907032270183445927 * u ^ 3 * v ^ 10
    + 8651254491779851942902828 * u ^ 2 * v ^ 11
    - 80115946613390952012885 * u * v ^ 12
    + 44151100393296850926 * v ^ 13
    + 105 * u ^ 12
    + 111337818333508248789 * u ^ 11 * v
    - 74674720936182298092930 * u ^ 10 * v ^ 2
    - 13575976708893635268568626 * u ^ 9 * v ^ 3
    + 175519360241020438387389123 * u ^ 8 * v ^ 4
    - 22578235036725232913012001 * u ^ 7 * v ^ 5
    + 685632655975243084716955860 * u ^ 6 * v ^ 6
    + 685632655975243084716955860 * u ^ 5 * v ^ 7
    - 22578235036725232913012001 * u ^ 4 * v ^ 8
    + 175519360241020438387389123 * u ^ 3 * v ^ 9
    - 13575976708893635268568626 * u ^ 2 * v ^ 10
    - 74674720936182298092930 * u * v ^ 11
    + 111337818333508248789 * v ^ 12
    - 455 * u ^ 11
    + 159561487140115731244 * u ^ 10 * v
    + 174695780104364520734642 * u ^ 9 * v ^ 2
    - 11101813741117032499783812 * u ^ 8 * v ^ 3
    + 201075954132759831412608055 * u ^ 7 * v ^ 4
    + 349154723555304342205053272 * u ^ 6 * v ^ 5
    + 120037255935309848803783612 * u ^ 5 * v ^ 6
    + 349154723555304342205053272 * u ^ 4 * v ^ 7
    + 201075954132759831412608055 * u ^ 3 * v ^ 8
    - 11101813741117032499783812 * u ^ 2 * v ^ 9
    + 174695780104364520734642 * u * v ^ 10
    + 159561487140115731244 * v ^ 11
    + 1365 * u ^ 10
    + 143135164756761661287 * u ^ 9 * v
    + 283824735558969676013571 * u ^ 8 * v ^ 2
    + 2841283696852964184955593 * u ^ 7 * v ^ 3
    - 5667068077333965779571054 * u ^ 6 * v ^ 4
    + 191014637062060944039908838 * u ^ 5 * v ^ 5
    + 191014637062060944039908838 * u ^ 4 * v ^ 6
    - 5667068077333965779571054 * u ^ 3 * v ^ 7
    + 2841283696852964184955593 * u ^ 2 * v ^ 8
    + 283824735558969676013571 * u * v ^ 9
    + 143135164756761661287 * v ^ 10
    - 3003 * u ^ 9
    + 83485085314001444082 * u ^ 8 * v
    - 14149343647392627703263 * u ^ 7 * v ^ 2
    + 1959056070055873652195160 * u ^ 6 * v ^ 3
    - 97551625043690470733963622 * u ^ 5 * v ^ 4
    - 46531375515452749172936340 * u ^ 4 * v ^ 5
    - 97551625043690470733963622 * u ^ 3 * v ^ 6
    + 1959056070055873652195160 * u ^ 2 * v ^ 7
    - 14149343647392627703263 * u * v ^ 8
    + 83485085314001444082 * v ^ 9
    + 5005 * u ^ 8
    + 31881828039654884597 * u ^ 7 * v
    - 167490774279805805587756 * u ^ 6 * v ^ 2
    + 2819912808713121841341252 * u ^ 5 * v ^ 3
    - 26167312382917423680651674 * u ^ 4 * v ^ 4
    - 26167312382917423680651674 * u ^ 3 * v ^ 5
    + 2819912808713121841341252 * u ^ 2 * v ^ 6
    - 167490774279805805587756 * u * v ^ 7
    + 31881828039654884597 * v ^ 8
    - 6435 * u ^ 7
    + 7844529197113035240 * u ^ 6 * v
    - 30988952407873752960468 * u ^ 5 * v ^ 2
    + 3116654341158724299627864 * u ^ 4 * v ^ 3
    + 1924699491602248664685678 * u ^ 3 * v ^ 4
    + 3116654341158724299627864 * u ^ 2 * v ^ 5
    - 30988952407873752960468 * u * v ^ 6
    + 7844529197113035240 * v ^ 7
    + 6435 * u ^ 6
    + 1196071300121674677 * u ^ 5 * v
    + 20439274318981208511135 * u ^ 4 * v ^ 2
    + 712650893196916561319241 * u ^ 3 * v ^ 3
    + 712650893196916561319241 * u ^ 2 * v ^ 4
    + 20439274318981208511135 * u * v ^ 5
    + 1196071300121674677 * v ^ 6
    - 5005 * u ^ 5
    + 105608490494850034 * u ^ 4 * v
    - 1295519266509406265411 * u ^ 3 * v ^ 2
    + 16061879206164618424444 * u ^ 2 * v ^ 3
    - 1295519266509406265411 * u * v ^ 4
    + 105608490494850034 * v ^ 5
    + 3003 * u ^ 4
    + 4830887024610855 * u ^ 3 * v
    + 14111349703986483150 * u ^ 2 * v ^ 2
    + 14111349703986483150 * u * v ^ 3
    + 4830887024610855 * v ^ 4
    - 1365 * u ^ 3
    + 94634825344812 * u ^ 2 * v
    - 17548052640024318 * u * v ^ 2
    + 94634825344812 * v ^ 3
    + 455 * u ^ 2
    + 549304034965 * u * v
    + 549304034965 * v ^ 2
    - 105 * u
    + 368941806 * v
    + 15

set_option maxHeartbeats 4000000 in
private theorem P_split (u v : ℝ) : P u v = (v - 1) ^ 15 + u * Pr u v := by
  rw [P_eq_printed]
  simp only [Pprinted, Pr]
  ring

/-- `P(0, 1 - t) = (-t)¹⁵` exactly. -/
theorem P_zero_one_sub (t : ℝ) : P 0 (1 - t) = (-t) ^ 15 := by
  rw [P_split]; ring

private theorem Pr_zero_one : Pr 0 1 = 2 ^ 69 := by
  norm_num [Pr]

private theorem analyticAt_Pr (q : ℝ × ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ => Pr p.1 p.2) q := by
  have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) q := analyticAt_fst
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) q := analyticAt_snd
  unfold Pr
  fun_prop

/-- `P_u(0, 1) = 2⁶⁹` exactly, as a true derivative. -/
theorem hasDerivAt_P_u : HasDerivAt (fun u : ℝ => P u 1) (2 ^ 69) 0 := by
  have hfun : (fun u : ℝ => P u 1) = fun u => u * Pr u 1 := by
    funext u; rw [P_split]; ring
  have hd : DifferentiableAt ℝ (fun u => Pr u 1) 0 := by
    unfold Pr
    fun_prop
  rw [hfun]
  have := (hasDerivAt_id' (0 : ℝ)).fun_mul hd.hasDerivAt
  convert this using 1
  simp [Pr_zero_one]

private theorem russell_cuspData : Nonempty (CuspData Pr (2 ^ 69)) :=
  exists_cuspData Pr analyticAt_Pr Pr_zero_one (by norm_num)

/-- The cusp germ of the Russell curve in the regular parameter `t = 1 - v`. -/
theorem russell_cusp_param : ∃ h b : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ AnalyticAt ℝ b 0 ∧
    h 0 = ((2 : ℝ) ^ 69)⁻¹ ∧ b 0 = 2 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      P (t ^ 15 * h t) (1 - t) = 0 ∧
      (t ^ 29 * h t ^ 2 / b t) * (t * b t) = (t ^ 15 * h t) ^ 2 ∧
      (1 - t ^ 29 * h t ^ 2 / b t) * (1 - t * b t) = (1 - t) ^ 2 ∧
      b t = ((2 - t + t ^ 29 * h t ^ 2) +
        √((2 - t + t ^ 29 * h t ^ 2) ^ 2 - 4 * t ^ 28 * h t ^ 2)) / 2 := by
  obtain ⟨D⟩ := russell_cuspData
  exact ⟨D.h, D.b, D.h_an, D.b_an, D.h_zero, D.b_zero, D.eventually_param P Pr P_split⟩

/-- **Local algebraic cusp parametrization at `β = 0`** for Guillera's degree-29 Russell
polynomial: an analytic `A` with `A 0 = 0`, `P(√(A β · β), √((1 - A β)(1 - β))) = 0` and
`0 < A β < 1` for small `β > 0`, and `A β / β²⁹ → 64⁻²⁸`. -/
theorem russell_cusp_germ :
    ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧ A 0 = 0 ∧
      (∀ᶠ β in 𝓝[>] (0 : ℝ),
        P (√(A β * β)) (√((1 - A β) * (1 - β))) = 0 ∧ 0 < A β ∧ A β < 1) ∧
      Tendsto (fun β => A β / β ^ 29) (𝓝[>] 0) (𝓝 (((64 : ℝ) ^ 28)⁻¹)) := by
  obtain ⟨A, hA, hA0, hev, hlim⟩ :=
    cusp_germ_of_split P Pr P_split analyticAt_Pr Pr_zero_one (by norm_num)
  refine ⟨A, hA, hA0, hev, ?_⟩
  convert hlim using 3
  norm_num

end Guillera1103.RussellCusp
