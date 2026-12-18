# The age-standardized rate of years lived with disability

Let the strata `a : α` of a
population, a finite type such as its age groups, have sizes `N a` and, for a cause with severity
levels `s : σ` and disability weights `w s`, prevalences `P a s`, so that the stratum's unadjusted
years lived with disability are `yld (P a) w = ∑ s, P a s * w s` and its rate per `100000` is
`100000 * yld (P a) w / N a`. Under a reference population with sizes `S a`, the age-standardized
rate is the directly standardized rate of the stratum rates `T a`: the crude rate
`directlyStandardizedRate S T = (∑ a, T a * S a) / ∑ a, S a` of a population with the reference
sizes and the stratum rates. It is

`directlyStandardizedRate S (fun a => 100000 * yld (P a) w / N a) =
  100000 * (∑ a, S a * (yld (P a) w / N a)) / ∑ a, S a`,

the rate per `100000` of the reference population if each of its strata had the years lived with
disability per person of the matching stratum. This holds for all real inputs, with `x / 0 = 0`: a
stratum with `N a = 0` has rate `0`, and both sides are `0` when `∑ a, S a = 0`.

GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522, Methods
(rates per 100 000 and age standardisation with the GBD standard population).
