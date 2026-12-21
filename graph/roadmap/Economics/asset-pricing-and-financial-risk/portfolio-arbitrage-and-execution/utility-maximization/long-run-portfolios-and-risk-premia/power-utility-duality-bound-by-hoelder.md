# Power-utility duality bound by Hölder's inequality

Let $X, M$ be random variables on a probability space with $X, M > 0$ almost surely and $E[XM] \le 1$, and let $p < 1$, $p \ne 0$, $q = p/(p - 1)$. Then

$$\frac1p E[X^p] \le \frac1p E[M^q]^{1-p},$$

with equality if $E[XM] = 1$ and $X^{p-1} = \alpha M$ for some constant $\alpha > 0$. In the [long-run portfolio setting](long-run-portfolio-choice-with-power-utility.md), applied to $X = X^\pi_T$ and $M = M^\eta_T$, this bounds the expected utility of every portfolio by a moment of every stochastic discount factor.

## Depends on

- [Long-run portfolio choice with power utility](long-run-portfolio-choice-with-power-utility.md)

## Proof

If $0 < p < 1$, Hölder's inequality with exponents $1/p$ and $1/(1 - p)$ gives

$$E[X^p] = E[(XM)^pM^{-p}] \le E[XM]^pE[M^{-p/(1-p)}]^{1-p} = E[XM]^pE[M^q]^{1-p} \le E[M^q]^{1-p},$$

and dividing by $p > 0$ gives the claim. If $p < 0$, then $0 < q < 1$ and Hölder's inequality with exponents $1/(1 - q)$ and $1/q$ gives

$$E[M^q] = E[(XM)^qX^{-q}] \le E[XM]^qE[X^{-q/(1-q)}]^{1-q} = E[XM]^qE[X^p]^{1-q}.$$

Since $1 - q = 1/(1 - p)$ and $q(1 - p) = -p$, raising to the power $1 - p$ gives $E[M^q]^{1-p} \le E[XM]^{-p}E[X^p] \le E[X^p]$, because $-p > 0$ and $E[XM] \le 1$; dividing by $p < 0$ reverses the inequality and gives the claim. If $E[XM] = 1$ and $X^{p-1} = \alpha M$, then $XM = \alpha^{1/(p-1)}M^q$ and $XM = \alpha^{-1}X^p$, so in each case the two functions in Hölder's inequality have proportional powers and it holds with equality, and the last inequality is an equality because $E[XM] = 1$.

## Sources

- P. Guasoni and S. Robertson, "Portfolios and risk premia for the long run", *The Annals of Applied Probability* 22(1):239–284, 2012, <https://doi.org/10.1214/11-AAP767>, read from the IMS electronic reprint arXiv:1203.1399v1, which differs from the original only in pagination and typographic detail: Section 1.3, Lemma 5; Appendix A, the proof of Lemma 5. The lemma states that equality holds if and only if $E[XM] = 1$ and $X^{p-1} = \alpha M$; the page states the "if" direction, which its proof gives.
