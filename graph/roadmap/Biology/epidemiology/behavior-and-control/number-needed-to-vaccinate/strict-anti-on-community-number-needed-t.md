# Both numbers needed to vaccinate decrease with the incidence and the case fatality

If the
case fatality `C` is positive, the community number needed to vaccinate
`NNV_community = 1 / (365 D C)` is a strictly decreasing function of the daily incidence `D` on
`(0, ∞)`, and so is the number with an added procedural risk `NNV_surgical = 1 / (S + 335 D C)`
when the procedure-attributable mortality `S = I R` is also nonnegative. If the incidence `D` is
positive, `NNV_community` is a strictly decreasing function of the case fatality `C` on `(0, ∞)`,
and so is `NNV_surgical` when also `S ≥ 0`. The four parts are
`strictAntiOn_community_incidence`, `strictAntiOn_numberNeededToVaccinate_incidence`,
`strictAntiOn_community_caseFatality` and `strictAntiOn_numberNeededToVaccinate_caseFatality`.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods.
