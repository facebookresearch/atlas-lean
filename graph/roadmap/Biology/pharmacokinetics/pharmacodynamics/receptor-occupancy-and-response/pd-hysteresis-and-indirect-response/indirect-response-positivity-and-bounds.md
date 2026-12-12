# Positivity and invariant bounds for indirect-response models

Starting from baseline $R_0 = k_{\mathrm{in}}/k_{\mathrm{out}}$, every Dayneka–Garg–Jusko indirect-response model has a unique global positive solution confined for all time within explicit concentration-independent pharmacological bounds.

**Theorem.** Let $C : [0, \infty) \to [0, \infty)$ be continuous, let $k_{\mathrm{in}}, k_{\mathrm{out}} > 0$ and $IC_{50}, SC_{50}, \gamma, S_{\max} > 0$, let $R_0 = k_{\mathrm{in}} / k_{\mathrm{out}}$, and let $R(t)$ solve one of the four [Dayneka–Garg–Jusko indirect-response models](indirect-pharmacodynamic-response-models.md) with $R(0) = R_0$. Assume $I_{\max} \in (0, 1)$ for Model II (and $I_{\max} \in (0, 1]$ for Model I). Then $R$ exists uniquely on $[0, \infty)$, remains strictly positive for all $t \ge 0$, and satisfies for every $t \ge 0$:

- *Model I*: $(1 - I_{\max})\,R_0 \le R(t) \le R_0$;
- *Model II*: $R_0 \le R(t) \le \dfrac{R_0}{1 - I_{\max}}$;
- *Model III*: $R_0 \le R(t) \le (1 + S_{\max})\,R_0$;
- *Model IV*: $\dfrac{R_0}{1 + S_{\max}} \le R(t) \le R_0$.

Moreover, whenever $\lim_{t \to \infty} C(t) = 0$, all four models satisfy $\lim_{t \to \infty} R(t) = R_0$.

**Proof sketch.** Each model is a scalar linear ODE $\dot{R} + a(t) R = b(t)$ with continuous coefficients $a(t) > 0$ and $b(t) \ge 0$ (since $1 - I_{\max} \le I(C) \le 1$ and $1 \le S(C) \le 1 + S_{\max}$, with $1 - I_{\max} > 0$ in Model II), so variation of constants yields a unique global solution $R(t) = e^{-\int_0^t a}(R_0 + \int_0^t e^{\int_0^s a} b(s)\,ds) > 0$. Comparing $b(t) - a(t) R$ at the upper and lower endpoints of each stated interval $[R_-, R_+]$ shows $b(t) - a(t) R_- \ge 0$ and $b(t) - a(t) R_+ \le 0$ for all $t \ge 0$, making $[R_-, R_+]$ positively invariant by differential comparison. As $C(t) \to 0$, $a(t) \to k_{\mathrm{out}} > 0$ and $b(t) \to k_{\mathrm{in}}$, forcing $R(t) \to k_{\mathrm{in}}/k_{\mathrm{out}} = R_0$.

## Depends on

- [Dayneka–Garg–Jusko indirect pharmacodynamic response models](indirect-pharmacodynamic-response-models.md)

## Proof depends on

- [Dayneka–Garg–Jusko indirect pharmacodynamic response models](indirect-pharmacodynamic-response-models.md)
- [Duhamel's formula (variation of constants)](../../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)

## Sources

- W. Krzyzanski and W. J. Jusko, "Mathematical formalism for the properties of four basic models of indirect pharmacodynamic responses", *Journal of Pharmacokinetics and Biopharmaceutics* 25(1) (1997), 107–123 (response bounds and baseline return), <https://doi.org/10.1023/A:1025723927981>.
- N. L. Dayneka, V. Garg, and W. J. Jusko, "Comparison of four basic models of indirect pharmacodynamic responses", *Journal of Pharmacokinetics and Biopharmaceutics* 21(4) (1993), 457–478, <https://doi.org/10.1007/BF01061691>.
