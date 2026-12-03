# Static 3,500 kcal per pound rule

The textbook figure that 1 lb of adipose tissue holds about 3,500 kcal is what motivates the 3,500 kcal rule, which estimates change in body weight, not adipose mass: each 3,500 kcal of cumulative deficit counts as one pound of body weight lost; held at a constant daily deficit, the rule predicts a straight-line loss that never levels off.

**Definition.** Let $W_0$ be the starting body weight in pounds and $\Delta EB$ the energy balance, energy intake minus energy expenditure, in kcal per day. The *3,500 kcal rule* is the estimate

$$W(t)=W_0+\frac{1}{3500}\int_0^t\Delta EB(s)\,ds ,$$

with $t$ in days: each 3,500 kcal of cumulative deficit counts as one pound of body weight lost, and each 3,500 kcal of surplus as one pound gained. The 3,500 kcal in the denominator is the textbook figure for 1 lb of adipose tissue, used here as an estimate for 1 lb of body-weight change; the two are not the same, because body weight lost is not only adipose tissue. The *static* rule is the case where $\Delta EB$ is held at its starting value, $\Delta EB(s)=\Delta EB_0$ for all $s$, so that

$$W(t)=W_0+\frac{\Delta EB_0\,t}{3500}.$$

With $\Delta EB_0<0$ the static rule gives a weight that falls by the same amount every day and has no plateau: $W(t)\to-\infty$ as $t\to\infty$, so it can only be read over a limited time.

## Context

Lippincott states that 1 lb of adipose tissue corresponds to about 3,500 kcal, so the effect of caloric restriction on the amount of adipose tissue can be estimated. The 3,500 kcal rule defined above is a different claim: it applies that same number to body weight, as Hall describes. They are not the same, because some of the weight lost is lean mass, which has a lower energy density than adipose tissue. The rule's origin assumes that only adipose tissue, taken as 87% fat, is lost. The required deficit per pound in fact depends on initial body fat: the 3,500 kcal figure roughly matches people with more than about 30 kg of body fat and overstates the deficit needed for leaner people, who lose a larger share of lean mass.

The main error of the rule in practice is using a static $\Delta EB$. Conservation of energy makes the cumulative deficit equal the energy lost from the body, so the integral form is reasonable when $\Delta EB$ is tracked over time; but $\Delta EB$ changes during an intervention, and holding it fixed at its starting value overestimates weight loss and predicts no plateau. Models in which intake and expenditure depend on the body's energy stores, such as the [settling-point model of leptin-regulated energy balance](../../physiology/endocrine-feedback/mathematical-homeostasis/energy-balance-models/settling-point-model-of-leptin-regulated-energy-balance.md), let $\Delta EB$ change over time.

## Depends on

None.

## Proof depends on

None.

## Expansion

The static form is the integral form with a constant integrand, $\int_0^t\Delta EB_0\,ds=\Delta EB_0\,t$. It is linear in $t$ with slope $\Delta EB_0/3500$ pounds per day, so for $\Delta EB_0<0$ it is unbounded below. No result about real weight change is stated here; the page defines the estimate so that dynamic models can be compared with it.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 26, "Obesity", Section VII.A, "Caloric restriction": because 1 lb of adipose tissue corresponds to about 3,500 kcal, the effect that caloric restriction will have on the amount of adipose tissue can be estimated.
- K. D. Hall, "What is the required energy deficit per unit weight loss?", *International Journal of Obesity* 32(3) (2008) 573–576, <https://doi.org/10.1038/sj.ijo.0803720>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2376744/>, abstract and introduction: the rule that a cumulative energy deficit of 3500 kcal is required per pound of weight loss (32.2 MJ per kg); its origin in a calculation that assumes exclusive loss of adipose tissue of 87% fat; the rule approximately matches obese subjects with initial body fat above 30 kg and overestimates the required deficit for people with less body fat.
- K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule wrong?", *International Journal of Obesity* 37(12) (2013), <https://doi.org/10.1038/ijo.2013.112>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3859816/>: the equation $W(t)=W_0+\Delta EB\times t/3500$ with $\Delta EB$ the difference between the rates of energy intake and expenditure; assuming a static $\Delta EB$ gives exaggerated weight loss with no plateau; conservation of energy makes the cumulative energy deficit, the integral of $\Delta EB$, equal the energy lost from the body.
