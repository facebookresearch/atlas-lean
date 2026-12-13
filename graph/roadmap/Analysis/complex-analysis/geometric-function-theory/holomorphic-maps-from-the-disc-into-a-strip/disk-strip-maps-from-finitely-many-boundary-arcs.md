# Disk-to-strip maps whose real parts mark finitely many boundary arcs

Fix $N\ge1$. Let $A$ be a union of $N$ open arcs of the unit circle, each of positive length and separated from the next by a gap of positive length. Lift their endpoints to angles $\alpha_1<\beta_1<\cdots<\alpha_N<\beta_N<\alpha_1+2\pi$, with the arcs traversed from $\alpha_j$ to $\beta_j$. Write $p=\sum_j(\beta_j-\alpha_j)/(2\pi)$. The normalized Schwarz integral

$$
 C_A(z)=\frac{1}{2\pi}\sum_{j=1}^N\int_{\alpha_j}^{\beta_j}\frac{e^{it}+z}{e^{it}-z}\,dt
$$

maps the open disk holomorphically into $0<\operatorname{Re}w<1$ and satisfies $C_A(0)=p$. Set $H_A=e^{i\pi C_A}$ and $B_A=(H_A-i)/(H_A+i)$. Then

$$
 H_A(z)=e^{i\pi p}\prod_{j=1}^N\frac{1-ze^{-i\beta_j}}{1-ze^{-i\alpha_j}}.
$$

The assignment $A\mapsto B_A$ is a bijection onto the finite Blaschke products of degree $N$ satisfying $\operatorname{Re}B_A(0)=0$. The inverse is a boundary operation: take the preimage of the **open upper semicircle** under the continuous boundary map. The starting endpoints map to $1$, and the ending endpoints to $-1$.

## Depends on

- [The open unit disc $D$](d.md): the domain is $D=\{z:|z|<1\}$, with its boundary circle oriented counterclockwise.
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): here a finite Blaschke product is a unimodular constant times $N$ factors $(z-a)/(1-\overline a z)$ with $|a|<1$, counting multiplicities. The factor at $a=0$ is $z$; the unimodular constants in other normalizations are absorbed into the leading constant.

## Proof depends on

- [Poisson Integral eq re herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral-eq-re-herglotz-integral.md): $\operatorname{Re} C_A$ is the Poisson integral of the indicator of $A$. The integrand defining $C_A$ is holomorphic in $z$ with uniform derivative bounds on compact subdisks. On each lifted arc write the integrand as $1+2ze^{-it}/(1-ze^{-it})$. The derivative of $\log(1-ze^{-it})$ in $t$ is $ize^{-it}/(1-ze^{-it})$, with the branch real at $z=0$. Integrating and exponentiating gives the product. Distinct endpoints mean no polynomial factors cancel, so $H_A$ has rational degree $N$.
- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md): the Poisson kernel is strictly positive inside the disk and has normalized circle integral one. Both $A$ and its complement have positive length, so $0<\operatorname{Re} C_A<1$ and $H_A$ lies in the upper half-plane. At every boundary point away from the endpoints the radial real part tends to the local indicator value: the kernel $(1-r^2)/|e^{it}-r e^{i\theta}|^2$ tends uniformly to zero off each fixed neighborhood of $e^{i\theta}$, and the indicator is constant near that point. By the rational formula $H_A$ there has a finite nonzero boundary value, negative real on $A$ and positive real in the gaps. Its Cayley transform $B_A$ therefore lies in the disk inside and has modulus one on the entire boundary, including at the simple poles and zeros of $H_A$, where it extends with values $1$ and $-1$. For real $h\ne0$, the imaginary part of $(h-i)/(h+i)$ has sign opposite to $h$. This gives the inverse arc rule. Also $|H_A(0)|=1$ implies $\operatorname{Re}B_A(0)=0$.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): divide $B_A$ by the finite Blaschke factors for all its zeros in $D$, counted with multiplicity. The quotient and its reciprocal are holomorphic there and continuous with unit modulus on the boundary. The maximum principle applied to both makes the quotient a unimodular constant. The number of factors is $N$: the Cayley map preserves rational degree, and the numerator and denominator of a finite Blaschke product do not cancel. Conversely, let $B$ be any such degree-$N$ product with $\operatorname{Re}B(0)=0$. On the circle, direct logarithmic differentiation gives the argument derivative of each individual factor as $(1-|a|^2)/|e^{it}-a|^2$, positive and of integral $2\pi$ by the Poisson normalization. Thus the boundary argument increases strictly by $2\pi N$ in one turn. Its preimage of the open upper semicircle consists of $N$ separated arcs, beginning over $1$ and ending over $-1$. The rational function $H=i(1+B)/(1-B)$ has degree $N$, and has simple poles and zeros at those starting and ending points, respectively. This accounts for all its poles and zeros, with multiplicity, on the Riemann sphere. Consequently $H/H_A$ is constant, since the two rational functions have identical divisors. The constant is positive because both functions are negative at any interior point of an arc on the boundary. Its modulus is one because $|H(0)|=|H_A(0)|=1$. Hence $H=H_A$ and $B=B_A$, proving surjectivity as well as uniqueness.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.19, (3.92)–(3.93), printed p. 120, for the disk Herglotz integral and its normalization at zero; its proof, printed pp. 120–121, gives the Poisson kernel for the real part. The endpoint product, degree, semicircle recovery rule and normalized bijection for arc indicators are deductions here.
