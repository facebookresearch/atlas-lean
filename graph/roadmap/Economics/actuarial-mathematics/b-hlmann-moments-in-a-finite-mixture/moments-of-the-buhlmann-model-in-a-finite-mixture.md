# Moment identities of the Bühlmann model in a finite latent mixture

Let $\Theta$ take values in a finite set, with law $\mu$. Let $S$ be a finite set, $f \colon S \to \mathbb{R}$, and for each value $\theta$ of $\Theta$ let $\nu_\theta$ be a probability law on $S$. Given $\Theta = \theta$, let $Y_1, \dots, Y_n$ ($n \ge 1$) be i.i.d. with law $\nu_\theta$, the joint law of $(\Theta, Y_1, \dots, Y_n)$ being the mixture over $\theta$ of the product laws, which gives $\{\theta\} \times B$ the mass $\mu(\{\theta\})\,\nu_\theta^{\otimes n}(B)$, and let $X_i = f(Y_i)$, with conditional mean $m(\theta) = E_{\nu_\theta}[f]$ and conditional variance $v(\theta) = \operatorname{Var}_{\nu_\theta}(f)$. With $\bar X = n^{-1}\sum_i X_i$, $a = \operatorname{Var}(m(\Theta))$ and $\bar v = E[v(\Theta)]$, one has $\operatorname{Cov}(m(\Theta), \bar X) = a$ and $\operatorname{Var}(\bar X) = a + \bar v/n$.

## Remarks

When $a + \bar v/n > 0$, the affine function $\alpha + \beta \bar X$ that minimizes $E[(\alpha + \beta \bar X - m(\Theta))^2]$ has $\beta = a/(a + \bar v/n)$, the credibility factor, and $\alpha = (1 - \beta)\,E[m(\Theta)]$ (*Bühlmann Model*, ACT 4630, section "Derivation of the Credibility factor in Bühlmann Model").

## Sources

- Lecture notes *Bühlmann Model*, ACT 4630, University of Manitoba, Winter 2017, section "Derivation of the Credibility factor in Bühlmann Model", <https://home.cc.umanitoba.ca/~farhadi/ACT4630Winter2017/Buhlmann.pdf>. The source states a special case or part of the statement.
