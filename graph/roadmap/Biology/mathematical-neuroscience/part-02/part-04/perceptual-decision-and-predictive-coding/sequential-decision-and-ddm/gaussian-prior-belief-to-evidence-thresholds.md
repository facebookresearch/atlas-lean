# Evidence thresholds for symmetric Gaussian-prior belief bounds

**Lemma (Drugowitsch et al., Eqs. (27)–(28)).** Let the signed drift $D$ have distribution $N(0,s^2)$ with $s>0$, where $N(m,v)$ denotes the normal law with mean $m$ and variance $v$. Let the accumulated evidence start at $X_0=0$ and have conditional law $X_t\mid(D=d)\sim N(dt,t)$ for $t>0$. Write $g(t,x)=\mathbb P(D\ge 0\mid X_t=x)$ for the belief computed from the posterior density, and let $\Phi$ denote the standard normal cumulative distribution function. For any observation time $t>0$, evidence level $x\in\mathbb R$, and upper belief threshold $q\in(1/2,1)$, the symmetric belief thresholds $1-q$ and $q$ give the equivalent continuation conditions

$$
1-q<g(t,x)<q
\quad\Longleftrightarrow\quad
-b<x<b,
\qquad b=\sqrt{t+s^{-2}}\,\Phi^{-1}(q).
$$

Apply the endpoint sufficiency lemma with $n=1$, $\delta=t$, and $Y_1=X_t$. The resulting Gaussian posterior gives $g(t,x)=\Phi(x/\sqrt{t+s^{-2}})$. Inverting the two inequalities uses strict monotonicity of $\Phi$ and the identity $\Phi^{-1}(1-q)=-\Phi^{-1}(q)$.

## Depends on

- [Endpoint sufficiency for a Gaussian drift prior](gaussian-drift-endpoint-sufficiency.md)

## Sources

- J. Drugowitsch, R. Moreno-Bote, A. K. Churchland, M. N. Shadlen, and A. Pouget, “The cost of accumulating evidence in perceptual decision making,” *Journal of Neuroscience* 32(11) (2012), 3612–3628, pp. 3621–3622, “Accumulation of evidence,” Eqs. (26)–(28). <https://doi.org/10.1523/JNEUROSCI.4010-11.2012>
