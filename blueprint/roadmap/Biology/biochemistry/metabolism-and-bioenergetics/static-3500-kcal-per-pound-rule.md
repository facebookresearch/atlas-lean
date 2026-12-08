# Static 3,500 kcal per pound rule

The textbook figure that 1 lb of adipose tissue holds about 3,500 kcal is what motivates the 3,500 kcal rule, which estimates change in body weight, not adipose mass: each 3,500 kcal of cumulative deficit counts as one pound of body weight lost; held at a constant daily deficit, the rule predicts a straight-line loss that never levels off.

**Definition.** Let $W_0$ be the starting body weight in pounds and $\Delta EB$ the energy balance, energy intake minus energy expenditure, in kcal per day. The _3,500 kcal rule_ is the estimate

$$W(t)=W_0+\frac{1}{3500}\int_0^t\Delta EB(s)\,ds ,$$

with $t$ in days, $t$ ranging over the reals, where $\Delta EB$ is interval-integrable from $0$ to $t$: each 3,500 kcal of cumulative deficit counts as one pound of body weight lost, and each 3,500 kcal of surplus as one pound gained. The 3,500 kcal in the denominator is the textbook figure for 1 lb of adipose tissue, used here as an estimate for 1 lb of body-weight change; the two are not the same, because body weight lost is not only adipose tissue. The _static_ rule is the case where $\Delta EB$ is held at its starting value, $\Delta EB(s)=\Delta EB_0$ for all $s$, so that

$$W(t)=W_0+\frac{\Delta EB_0\,t}{3500}.$$

With $\Delta EB_0<0$ the static rule gives a weight that changes by the same amount, $\Delta EB_0/3500$ pounds (a fall of $|\Delta EB_0|/3500$ pounds), every day and has no plateau: $W(t)\to-\infty$ as $t\to\infty$, so it can only be read over a limited time.

## Expansion

The static form is the integral form with a constant integrand, $\int_0^t\Delta EB_0\,ds=\Delta EB_0\,t$. It is linear in $t$ with slope $\Delta EB_0/3500$ pounds per day, so for $\Delta EB_0<0$ it is unbounded below. No result about real weight change is stated here; the page defines the estimate so that dynamic models can be compared with it.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 26, "Obesity", Section VII.A, "Caloric restriction": because 1 lb of adipose tissue corresponds to about 3,500 kcal, the effect that caloric restriction will have on the amount of adipose tissue can be estimated.
- K. D. Hall, "What is the required energy deficit per unit weight loss?", *International Journal of Obesity* 32(3) (2008) 573–576, <https://doi.org/10.1038/sj.ijo.0803720>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2376744/>, abstract and introduction: the rule that a cumulative energy deficit of 3500 kcal is required per pound of weight loss (32.2 MJ per kg); its origin in a calculation that assumes exclusive loss of adipose tissue of 87% fat; the rule approximately matches obese subjects with initial body fat above 30 kg and overestimates the required deficit for people with less body fat.
- K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule wrong?", *International Journal of Obesity* 37(12) (2013), <https://doi.org/10.1038/ijo.2013.112>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3859816/>: the equation $W(t)=W_0+\Delta EB\times t/3500$ with $\Delta EB$ the difference between the rates of energy intake and expenditure; assuming a static $\Delta EB$ gives exaggerated weight loss with no plateau; conservation of energy makes the cumulative energy deficit, the integral of $\Delta EB$, equal the energy lost from the body.
