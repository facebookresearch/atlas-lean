# Predictable quadratic variation of Dynkin martingales for bounded-rate jump processes

Let $E$ be a compact metric space and $\mu$ a kernel on $E$ with $x\mapsto\mu(x,\cdot)$ weakly continuous and $\lambda=\sup_x\mu(x,E)<\infty$, and let

$$Bf(x)=\int_E\bigl(f(y)-f(x)\bigr)\,\mu(x,dy),\qquad f\in C(E),$$

be the bounded generator of the [bounded-rate jump Markov process](../../markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md) $X$, a càdlàg process that is Markov with semigroup $e^{tB}$ with respect to a filtration $(\mathcal F_t)$. For real-valued $f\in C(E)$ put

$$M^f_t=f(X_t)-f(X_0)-\int_0^tBf(X_s)\,ds,\qquad\Gamma(f)(x)=B(f^2)(x)-2f(x)\,Bf(x)=\int_E\bigl(f(y)-f(x)\bigr)^2\mu(x,dy).$$

Then $M^f$ is a square-integrable martingale; $(M^f_t)^2-\int_0^t\Gamma(f)(X_s)\,ds$ is a martingale; $0\le\Gamma(f)\le4\lambda\|f\|_\infty^2$; and for every bounded stopping time $\tau$ and $\delta>0$,

$$\mathbb E\bigl[(M^f_{\tau+\delta}-M^f_\tau)^2\bigr]\le4\lambda\|f\|_\infty^2\,\delta .$$

Since $B$ is bounded on $C(E)$, $f^2$ lies in its domain for every $f\in C(E)$. The result applies to finite products of such processes moving independently, with the sum of the coordinate jump kernels.

## Proof

**Dynkin's identity in the given filtration.** Write $T_t=e^{tB}$ and $\mathbb E_s[\,\cdot\,]=\mathbb E[\,\cdot\mid\mathcal F_s]$. Uniformization gives $B:C(E)\to C(E)$ with $\|Bg\|_\infty\le 2\lambda\|g\|_\infty$. Thus $r\mapsto T_rg$ has norm derivative $T_rBg$. For $0\le s\le t$ the Markov property in $\mathcal F_s$ gives

$$\mathbb E_s[g(X_t)-g(X_s)]=(T_{t-s}g-g)(X_s)
=\int_s^t (T_{u-s}Bg)(X_s)\,du
=\mathbb E_s\!\left[\int_s^t Bg(X_u)\,du\right].$$

The last equality is conditional Fubini: $Bg(X_u)$ is bounded and adapted with càdlàg paths, hence progressively measurable. This argument works for any initial law of $X_0$; it uses only the stated conditional Markov property, not a Poisson clock in the filtration. With $g=f$ it proves the martingale assertion for $M=M^f$, which starts at zero, has càdlàg paths and satisfies $|M_u|\le 2\|f\|_\infty+T\|Bf\|_\infty$ on every interval $[0,T]$. In particular $M_u$ is square integrable.

**The conditional square increment.** Fix $s\le t$ and write $Y_u=f(X_u)$, $b_u=Bf(X_u)$, $c_u=B(f^2)(X_u)$, and $A=\int_s^t b_u\,du$. All three processes are bounded and progressively measurable, so the products below admit conditional Fubini on this finite interval. Dynkin's identity for $f^2$ and for $f$, with $Y_s$ known at time $s$, gives

$$\mathbb E_s[(Y_t-Y_s)^2]=\mathbb E_s\!\left[\int_s^t(c_u-2Y_s b_u)\,du\right].$$

For the mixed term, split $Y_t-Y_s$ at time $u$. Since $b_u$ is $\mathcal F_u$-measurable, conditioning first at $u$ replaces $Y_t-Y_u$ under $\mathbb E_s[b_u(\,\cdot\,)]$ by $\int_u^t b_v\,dv$, by the same identity for $f$. Hence

$$\mathbb E_s[(Y_t-Y_s)A]
=\mathbb E_s\!\left[\int_s^t (Y_u-Y_s)b_u\,du\right]
 +\mathbb E_s\!\left[\int_s^t\!\int_u^t b_u b_v\,dv\,du\right].$$

The two triangles of $[s,t]^2$ have equal integrals of $b_u b_v$ and the diagonal has measure zero. Thus the double integral is $A^2/2$ pathwise. Expanding $(M_t-M_s)^2=(Y_t-Y_s-A)^2$ now cancels the $A^2$ term and yields

$$\mathbb E_s[(M_t-M_s)^2]
=\mathbb E_s\!\left[\int_s^t(c_u-2Y_u b_u)\,du\right]
=\mathbb E_s\!\left[\int_s^t\Gamma(f)(X_u)\,du\right].$$

**Identifying the bracket.** Subtracting the two kernel integrands in $B(f^2)-2fBf$ gives $(f(y)-f(x))^2$. It is nonnegative, at most $4\|f\|_\infty^2$, and zero for $y=x$: self-transitions contribute nothing, and $\Gamma(f)(x)=0$ at a state of zero rate. In particular the zero kernel gives a zero bracket without any division by a rate. The function $\Gamma(f)$ is continuous since $f,Bf,B(f^2)$ are continuous. Therefore

$$C_t=\int_0^t\Gamma(f)(X_u)\,du$$

is adapted by progressive measurability. It is increasing, starts at zero, and is Lipschitz in $t$ with constant $4\lambda\|f\|_\infty^2$. It is the **continuous adapted integral**, not the possibly jumping integrand, that is predictable. On $[0,T]$ both $M$ and $C$ have deterministic bounds. In particular $\mathbb E_s[M_s(M_t-M_s)]=M_s\mathbb E_s[M_t-M_s]=0$. Adding this cross term twice to the square-increment identity proves $\mathbb E_s[M_t^2-C_t]=M_s^2-C_s$. This is a true martingale on every bounded interval, so $C$ is the predictable quadratic variation $\langle M\rangle$.

**Bounded stopping times.** If $\tau\le T$ and $\rho=\tau+\delta$, then $\rho$ is a stopping time: $\{\rho\le t\}$ is empty for $t<\delta$ and belongs to $\mathcal F_{t-\delta}\subseteq\mathcal F_t$ otherwise. Both times lie in $[0,T+\delta]$. Apply [optional stopping for right-continuous martingales](optional-stopping-right-continuous.md) first to $M$ and then to $M^2-C$. The first identity gives $\mathbb E[M_\rho-M_\tau\mid\mathcal F_\tau]=0$, so the cross term with the bounded $\mathcal F_\tau$-measurable $M_\tau$ again vanishes. The second then gives

$$\mathbb E[(M_\rho-M_\tau)^2\mid\mathcal F_\tau]
=\mathbb E[C_\rho-C_\tau\mid\mathcal F_\tau]
\le 4\lambda\|f\|_\infty^2\delta.$$

Taking expectations proves the estimate.

**Independent coordinates.** For $x=(x_1,\ldots,x_N)$ let $x^{i:y}$ replace only $x_i$ by $y$. The product kernel at $x$ is the sum of the images of $\mu_i(x_i,dy)$ under $y\mapsto x^{i:y}$. Indeed, on a product of coordinate test functions the independent semigroup is the product of the coordinate semigroups. Differentiating gives the sum of their coordinate generators. These are bounded commuting operators on $C(\prod_i E_i)$: they act by integrating in one coordinate, preserve continuity by uniform approximation by finite sums of products, and commute by Fubini. The exponential of their sum thus agrees with the product semigroup on product functions and, by uniform density and boundedness, on all continuous functions. For a product-space test function $f$ the bracket density is consequently

$$\Gamma(f)(x)=\sum_{i=1}^N\int (f(x^{i:y})-f(x))^2\,\mu_i(x_i,dy).$$

The rate in the estimate is $\sup_x\sum_i\mu_i(x_i,E_i)$, not the rate of a single coordinate. It is at most $\sum_i\lambda_i$, hence at most $N\lambda$ when each coordinate has rate bounded by $\lambda$.

For a two-state check take rates $\mu(0,\{1\})=2$, $\mu(1,\{0\})=5$, with no self-transitions, and $f(0)=-1$, $f(1)=1$. Then $f^2=1$ and $B(f^2)=0$, but $Bf=(4,-10)$ and $\Gamma(f)=(8,20)$. The bracket accumulates at a different positive rate in each state; using $B(f^2)$ alone would miss it entirely.

## Depends on

- [Bounded-rate jump Markov process on a compact space by uniformization](../../markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md)

## Proof depends on

- [Optional stopping for right-continuous martingales](optional-stopping-right-continuous.md)

## Expansion

The remaining source question is which passage identifies the predictable square compensator for this bounded jump kernel and supports the second-moment estimate between the two bounded stopping times. A passage giving only the generator–martingale identity would not locate those steps.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>. Background on Markov processes; no specific passage for the bracket and stopped estimate is identified here.
