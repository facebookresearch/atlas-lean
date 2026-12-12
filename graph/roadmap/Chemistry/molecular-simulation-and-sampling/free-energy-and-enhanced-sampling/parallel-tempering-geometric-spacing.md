# Geometric Temperature Spacing for Parallel Tempering

For a system with constant heat capacity, the mean replica-exchange acceptance between two temperatures depends only on their ratio, so equal acceptance requires a geometric temperature ladder, and the number of replicas grows like the square root of the heat capacity.

Let $c>0$ and suppose the potential energy has density of states proportional to $E^{c-1}$ on $(0,\infty)$, so that at inverse temperature $\beta$ the canonical energy law is the Gamma law with shape $c$ and rate $\beta$, with constant heat capacity $ck_B$. For temperatures $T_1 < T_2$, with $\beta_i=1/(k_BT_i)$ and independent energies $E_i$ drawn at $\beta_i$, the mean swap acceptance is $\mathcal A=\mathbb{E}\big[\min\big(1,e^{(\beta_1-\beta_2)(E_1-E_2)}\big)\big]$. Let $R=T_2/T_1$ and let $I_x(c,c)$ be the regularized incomplete beta function.

(a) Incomplete beta law: the acceptance depends on $T_1,T_2$ only through $R$, namely

$$
\mathcal A=2\,I_{1/(1+R)}(c,c),
$$

which decreases strictly and continuously from $1$ at $R=1$ to $0$ as $R\to\infty$.

(b) Hence a ladder $T_{\min}=T_0 < T_1 < \dots < T_n=T_{\max}$ has all neighbouring acceptances equal if and only if it is geometric, $T_k=T_{\min}(T_{\max}/T_{\min})^{k/n}$. For a target $p\in(0,1)$ let $R_c(p)$ solve $2I_{1/(1+R)}(c,c)=p$; the minimal number of replicas with every neighbouring acceptance at least $p$ is $K_c(p)=1+\lceil\log(T_{\max}/T_{\min})/\log R_c(p)\rceil$.

(c) As $c\to\infty$ with $p$ and $T_{\max}/T_{\min}>1$ fixed,

$$
\sqrt c\,\log R_c(p)\to2\operatorname{erfc}^{-1}(p),\qquad \frac{K_c(p)}{\sqrt c\,\log(T_{\max}/T_{\min})}\to\frac{1}{2\operatorname{erfc}^{-1}(p)} ,
$$

so for an extensive heat capacity the number of replicas grows like the square root of system size.

## Context

Choosing the temperature ladder is the main design decision in replica-exchange simulations; this exact result justifies the ubiquitous geometric spacing and quantifies why replica exchange becomes expensive for large systems.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $X_i=\beta_iE_i$ independent standard Gamma variables of shape $c$, the exponent is $(R-1)(X_1/R-X_2)$, which depends only on $R$. Splitting the expectation at zero and changing variables $x_1=Ry_1$, $x_2=y_2/R$ in the part where the exponent is negative turns it into $\mathbb{P}(X_2>RX_1)$, so $\mathcal A=\mathbb{P}(X_1\ge RX_2)+\mathbb{P}(X_2>RX_1)$; since $X_1/(X_1+X_2)$ is Beta$(c,c)$ and symmetric, this equals $2I_{1/(1+R)}(c,c)$. Strict monotonicity in $R$ gives (b), because the product of the neighbouring ratios is $T_{\max}/T_{\min}$ and each ratio must be at most $R_c(p)$. For (c), the Beta$(c,c)$ law is asymptotically normal with mean $1/2$ and variance $1/(8c)$, so $\mathcal A\to\operatorname{erfc}(\delta/2)$ when $\sqrt c\log R\to\delta$, and inverting gives the limits. The prerequisites are the Beta-Gamma relation, monotonicity of the incomplete beta function, and the central limit theorem for Beta laws with uniform convergence of distribution functions.

## Sources

- A. Kone, D. A. Kofke, Selection of temperature intervals for parallel-tempering simulations, J. Chem. Phys. 122 (2005) 206101. [doi:10.1063/1.1917749](https://doi.org/10.1063/1.1917749)
- C. Predescu, M. Predescu, C. V. Ciobanu, The incomplete beta function law for parallel tempering sampling of classical canonical systems, J. Chem. Phys. 120 (2004) 4119-4128. [doi:10.1063/1.1644093](https://doi.org/10.1063/1.1644093)
