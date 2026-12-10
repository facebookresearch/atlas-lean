# Weight Rule

The 3,500 kcal rule estimate of body weight in pounds after `t` days, starting from `W0`
pounds, given the energy balance `dEB` (energy intake minus energy expenditure) in kcal per
day: `W0 + (∫ s in 0..t, dEB s) / 3500`. Each 3,500 kcal of cumulative deficit counts as
one pound of body weight lost, and each 3,500 kcal of surplus as one pound gained. The
3,500 kcal in the denominator is the textbook figure for 1 lb of adipose tissue, used here
as an estimate for 1 lb of body-weight change; the two are not the same, because body
weight lost is not only adipose tissue. The integral is meaningful only when `dEB` is
interval-integrable from `0` to `t` (`IntervalIntegrable dEB volume 0 t`); otherwise Lean's
totalized integral returns zero.

## Sources

- K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule wrong?", *International Journal of Obesity* 37(12) (2013), https://doi.org/10.1038/ijo.2013.112 (the integral of the energy balance is the cumulative deficit).
- K. D. Hall, "What is the required energy deficit per unit weight loss?", *International Journal of Obesity* 32(3) (2008), https://doi.org/10.1038/sj.ijo.0803720 (3,500 kcal per pound of weight loss).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 26, "Obesity", Section VII.A, "Caloric restriction" (1 lb of adipose tissue holds about 3,500 kcal).
