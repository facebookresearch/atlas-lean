# Fourier completions for bounded disc temperatures

Let $g$ be a measurable real boundary temperature on the unit circle, $0\le g\le1$ almost everywhere, with normalized arclength $dm=d\theta/(2\pi)$. Write $c_k=\int g(e^{i\theta})e^{-ik\theta}\,dm$ and $p=c_0$. These are also the coefficients of the harmonic temperature inside the disc: its holomorphic completion with real value at zero is $F(z)=p+2\sum_{k\ge1}c_k z^k$. Given $p,c_1,\ldots,c_n$ ($n\ge0$), the following algorithm tests feasibility and returns **the entire closed disk of possible $c_{n+1}$**. Profiles are identified up to arclength-null sets.

If $p\notin[0,1]$ the data are impossible. For $p=0$ or $1$, only the constant profile $p$ is possible, so all positive-index coefficients must vanish. Otherwise let $h=e^{i\pi p}$ and set

$$\Psi(w)=\frac{e^{i\pi w}-h}{e^{i\pi w}-\bar h},\qquad B_0=\Psi(F),\qquad \gamma_j=B_j(0).$$

Use Taylor series modulo the available order, so $B_0$ is known through degree $n$ and $\gamma_0=0$. While $j<n$ and $|\gamma_j|<1$, compute

$$B_{j+1}(z)=\frac{B_j(z)-\gamma_j}{z(1-\bar\gamma_j B_j(z))}.$$

An encountered $|\gamma_j|>1$ means infeasibility. At $|\gamma_j|=1$, $B_j$ must be the constant $\gamma_j$: reject if any of its available higher coefficients is nonzero. Otherwise the completion is unique: reverse the previous steps by $B_i=(\gamma_i+zB_{i+1})/(1+\bar\gamma_i zB_{i+1})$, and take $c_{n+1}=\tfrac12[z^{n+1}]\Psi^{-1}(B_0)$. The notation $[z^k]$ means Taylor coefficient, not derivative.

If $|\gamma_j|<1$ for every $0\le j\le n$, the center $C$ of the disk is obtained by starting with $B_{n+1}\equiv0$, reversing all steps from $i=n$ to zero, and taking $C=\tfrac12[z^{n+1}]\Psi^{-1}(B_0)$. Its radius is

$$R=\frac{\sin(\pi p)}{\pi}\prod_{j=1}^{n}(1-|\gamma_j|^2).$$

Each boundary coefficient of a **positive-radius disk** has a unique representing temperature. It is the indicator of exactly $n+1$ nonempty arcs separated by nonempty gaps. For earlier termination at $j$ the unique profile is the indicator of exactly $j$ such arcs. Conversely the mean and first $n$ positive-index coefficients of an indicator of at most $n$ arcs determine it among *all* $[0,1]$-valued profiles. Endpoints can be recovered by solving two polynomial equations from the reversed finite recursion. Here and below arcs are counted after merging adjacent pieces and discarding null sets.

**Stability at a nonconstant arc profile.** For $E$ consisting of $d$ separated nonempty arcs, $1\le d\le n$, put $\epsilon=\max_{0\le k\le n}|c_k(g)-c_k(\mathbf1_E)|$. For small $\epsilon$ one has $\|g-\mathbf1_E\|_{L^1(dm)}\le C_E\sqrt\epsilon$. For each such fixed $E$ and fixed $n$, no higher exponent works uniformly near $\mathbf1_E$ among all bounded temperatures, even at its exact mean.

## Depends on

- [Herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md): the holomorphic completion is the integral of $(e^{i\theta}+z)/(e^{i\theta}-z)$ against $g\,dm$. The geometric series on smaller discs gives the stated coefficients, and its real part is the Poisson integral. Taking the value at zero fixes the otherwise arbitrary imaginary constant.

## Proof depends on

- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md): the Poisson kernel $(1-|z|^2)/|e^{i\theta}-z|^2$ has mean one and is strictly positive inside. Thus $0<p<1$ implies $0<\operatorname{Re}F<1$, even when the boundary temperature takes its extreme values on sets of positive length. Exponentiation maps this strip bijectively onto the upper half-plane, followed in $\Psi$ by its disc map taking $h$ to zero. The inverse used in the algorithm is

$$\Psi^{-1}(b)=\frac{1}{i\pi}\log\frac{h-\bar h b}{1-b},$$

with logarithm having imaginary part in $(0,\pi)$. In particular every holomorphic map to the closed unit disc with $B_0(0)=0$ takes values in the open disc, by the maximum principle, and yields a normalized strip map.
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): conversely the real part $u$ of any such normalized strip map gives a unique admissible boundary function, not merely a possibly singular boundary measure. For $F=p+2\sum a_k z^k$, the Fourier coefficients of $u(re^{i\theta})$ are $p$, $a_k r^k$ and their conjugates. By orthogonality, $p^2+2\sum_{k\ge1}|a_k|^2r^{2k}\le1$ since $0<u<1$. Letting $r\uparrow1$ gives a square-summable sequence. Completeness of the circle Fourier system yields the $L^2$ limit $g$ of the radial functions (coefficient convergence by dominated summation). As $[0,1]$-valued functions form a closed subset of real $L^2$, $0\le g\le1$ almost everywhere. Uniqueness follows from the same completeness. This proves the correspondence in both directions and deals also with $B_0\equiv0$.
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../schwarz-pick-lemma/schwarz-lemma.md): at a strictly interior parameter $\gamma$, applying the disc automorphism $(b-\gamma)/(1-\bar\gamma b)$ and then dividing its zero at zero by $z$ gives another function of modulus at most one by Schwarz's lemma. Conversely every such function is allowed at the next step by the reverse formula. A unimodular value at zero forces constancy by the maximum principle. The formal recursions invert each other modulo their indicated orders, since the relevant denominators have nonzero constant terms. Thus every permissible tail yields the required input jet and an impossible step precludes any representative.

To obtain the disk rather than just a test, vary $B_{n+1}(0)=\eta$ over $|\eta|\le1$ (constant tails suffice for existence). For two tails $U,V$ at one reverse step the difference is

$$\frac{z(1-|\gamma|^2)(U-V)}{(1+\bar\gamma zU)(1+\bar\gamma zV)}.$$

Relative to the zero tail, all coefficients of $B_0$ through degree $n$ are unchanged, and the **change** at degree $n+1$ is $\eta\prod_{j=0}^n(1-|\gamma_j|^2)$. Under $\Psi^{-1}$ and division by two this difference is multiplied by $1/(2\Psi'(p))=\sin(\pi p)/(\pi h)$. This proves the center and radius, surjectivity onto the whole disk and uniqueness on its boundary, since a unimodular $\eta$ forces the tail to be constant.
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): a finite Blaschke product here is a unimodular constant times finitely many factors $(z-a)/(1-\bar a z)$ with $|a|<1$, including $z$ at a zero at the origin. Starting from a unimodular constant tail after $d$ iterations, multiplication by $z$ increases degree by one; disc automorphisms preserve rational degree and modulus one on the boundary. The reversed map is thus a finite Blaschke product of degree $d$. Indeed any rational disc map without poles on the closed disc and unimodular on the circle has this form: divide out its interior zeros, counting multiplicity, and apply the maximum principle to the quotient and its reciprocal. At each boundary point a degree-$d$ product traverses the circle with strictly positive angular speed, the sum of $(1-|a|^2)/|e^{i\theta}-a|^2$ over its factors, by logarithmic differentiation. Each summand integrates to $2\pi$ as a Poisson kernel. Thus each boundary value has $d$ distinct preimages and the preimages of any two distinct values alternate.

In particular the real boundary values of $H=(h-\bar h B_0)/(1-B_0)$ change sign at the preimages of $B_0=1$ and $B_0=h/\bar h$. These give respectively the poles and zeros of $H$. They are simple and distinct. Off these points $\operatorname{Re}\Psi^{-1}(B_0)$ has boundary value one where $H<0$, zero where $H>0$, by the specified branch of the logarithm. Dominated convergence for the bounded real part identifies these values with $g$. The negative portions give exactly $d$ arcs, and solving $B_0=1$ and $B_0=h/\bar h$ after clearing denominators gives their endpoints; test the sign of $H$ in each gap to label them.

In the other direction let $E$ have $d$ genuine arcs with cyclically ordered starts $\alpha_j$ and ends $\beta_j$, and put $p=m(E)$. Termwise integration of the geometric series gives $2c_k=\sum_j(e^{-ik\alpha_j}-e^{-ik\beta_j})/(i\pi k)$ for $k>0$. Summing the logarithmic series and exponentiating gives

$$e^{i\pi F(z)}=h\prod_{j=1}^d\frac{1-ze^{-i\beta_j}}{1-ze^{-i\alpha_j}}.$$

This is rational of degree $d$ with no cancellations. Its boundary values are real except at the poles: away from the endpoints the Poisson integrals of the indicator tend to its local constant value because the kernel has mean one and uniformly tends to zero away from that point. Thus $B_0$ is rational inner of degree $d$; it has no circle poles, since its construction is disc-valued and at poles of $H$ its value is the removable limit one. Conversely applying the direct recursion to a nonconstant finite product reduces its degree by one at each step: the automorphism preserves degree, introduces a zero at the origin, and division by $z$ removes one factor. It terminates in a unimodular constant at exactly $d$. This proves the endpoint recovery and uniqueness for $d\le n$ and the precise termination assertions, without assuming a finite-arc prior on competing temperatures.

For the stability bound let $P(\theta)$ be, up to sign, the product of $\sin((\theta-t)/2)$ over the $2d$ endpoints $t$. This is a real trigonometric polynomial of degree $d$ because there is an even number of factors. Its simple zeros separate its signs, so choose $P>0$ in $E$ and $P<0$ outside the closure. With $K=\sum_{|k|\le d}|\widehat P(k)|$ we have

$$\int |P|\,|g-\mathbf1_E|\,dm=\int P(\mathbf1_E-g)\,dm\le K\epsilon.$$

Both signs of the moment indices are controlled since the temperatures are real. Write $D(\theta)$ for circular distance to the nearest endpoint. The continuous ratio $|P|/D$ off the endpoints has strictly positive limits there, hence a lower bound $a_E>0$ everywhere off the zeros. For $0<\rho<\pi$, $m\{D<\rho\}\le 2d\rho/\pi$. Splitting the error integral at this set gives $\|g-\mathbf1_E\|_1\le 2d\rho/\pi+K\epsilon/(a_E\rho)$; take $\rho=\sqrt\epsilon$ for small positive errors (or let $\rho\downarrow0$ if $\epsilon=0$). For sharpness at a hot-to-cold endpoint exchange adjacent hot and cold intervals of equal angular length $s$, small enough not to meet any other endpoint. The mean is fixed, the $L^1(dm)$ error is $s/\pi$, and for $1\le k\le n$ the absolute moment difference is $2\sin^2(ks/2)/(\pi k)\le ns^2/(2\pi)$. This excludes every exponent greater than $1/2$ at the given profile. The perturbed profile need only be an admissible bounded temperature, not a union of at most $n$ arcs.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.12)–(6.4.14), printed pp. 228–229, for the forward circle Fourier and disc Poisson formulas. The bounded-data completion disk, finite-arc extremizers and recovery, and quantitative stability and sharpness are deductions here.
