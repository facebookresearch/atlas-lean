# Static 3,500 kcal per pound rule

Let $W_0$ be a starting body weight in pounds. For an energy balance $\Delta EB$, energy intake minus energy expenditure in kcal per day, and a real number $t$ of days such that $\Delta EB$ is interval-integrable between $0$ and $t$, the [3,500 kcal rule estimate](static-energy-balance-estimates/weight-rule.md) of body weight in pounds after $t$ days is

$$W(t) = W_0 + \frac{1}{3500}\int_0^t \Delta EB(s)\,ds .$$

With the energy balance held at its starting value $\Delta EB_0$, that is $\Delta EB(s) = \Delta EB_0$ for all $s$, this estimate is the [static rule](static-energy-balance-estimates/static-weight.md)

$$W(t) = W_0 + \frac{\Delta EB_0\, t}{3500}$$

for every real $t$. The static rule changes by the same amount every day: $W(t+1) - W(t) = \Delta EB_0/3500$ for every real $t$. If $\Delta EB_0 < 0$, it has no plateau: $W(t) \to -\infty$ as $t \to \infty$.

## Remarks

**The source's claims beyond the statement above.** Hall (2008), first paragraph of the text: among the most widespread weight-loss rules is that losing one pound in body weight takes 3500 kcal of cumulative energy deficit, that is, 32.2 MJ per kg; the rule goes back to a calculation in which only adipose tissue, 87% fat, is lost. Hall (2008), abstract: in obese subjects whose initial body fat exceeds 30 kg, the rule of thumb roughly agrees with the energy density predicted for the weight lost, but for people with less initial body fat it overstates how large a cumulative energy deficit each unit of weight lost needs.

Hall and Chow (2013), third paragraph: assuming, as is usual, that ΔEB stays fixed gives weight-loss predictions that are too large and never plateau. Fourth paragraph: energy conservation makes the cumulative energy deficit, which is the integral of ΔEB, equal to the energy the body loses; the 3500-kcal rule came from the calculation that adipose tissue holds about 3500 kcal per pound.

## Sources

- K. D. Hall, "What is the required energy deficit per unit weight loss?", *International Journal of Obesity* 32(3) (2008) 573–576, <https://doi.org/10.1038/sj.ijo.0803720>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2376744/>, abstract and introduction: the rule that a cumulative energy deficit of 3500 kcal is required per pound of weight loss (32.2 MJ per kg); its origin in a calculation that assumes exclusive loss of adipose tissue of 87% fat; the rule approximately matches obese subjects with initial body fat above 30 kg and overestimates the required deficit for people with less body fat.
- K. D. Hall and C. C. Chow, "Why is the 3500 kcal per pound weight loss rule wrong?", *International Journal of Obesity* 37(12) (2013), <https://doi.org/10.1038/ijo.2013.112>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3859816/>: the equation $W(t)=W_0+\Delta EB\times t/3500$ with $\Delta EB$ the difference between the rates of energy intake and expenditure; assuming a static $\Delta EB$ gives exaggerated weight loss with no plateau; conservation of energy makes the cumulative energy deficit, the integral of $\Delta EB$, equal the energy lost from the body.
