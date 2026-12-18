# Sharp Cayley errors on nonuniform time meshes

Fix $T>0$. For a self-adjoint, possibly unbounded generator $A$ on a complex Hilbert space, approximate $u'=-iAu$ through time $T$ by midpoint steps on a finite mesh $h_j>0$, $\sum_j h_j=T$. Write

$$R_h(A)=(I-ihA/2)(I+ihA/2)^{-1},\quad Q_{\mathbf h}(A)=\prod_j R_{h_j}(A),\quad K=\sum_j h_j^3,\quad H=\max_j h_j.$$

For $s\ge0$ use the domain norm $\|v\|_s=\|(I+A^2)^{s/2}v\|$. Let $E_s(\mathbf h)$ be the supremum over self-adjoint $A$ of the error norm from that domain to the ambient Hilbert space. The universal error is exactly

$$E_s(\mathbf h)=\sup_{r\ge0}\frac{2|\sin(\tfrac12\sum_j f(h_j r))|}{(1+r^2)^{s/2}},\qquad f(x)=x-2\arctan(x/2).$$

One fixed multiplication operator realizes this norm formula for **all** meshes and all $s$. In particular $E_0=2$ for every mesh, although for each fixed $A$ the products converge strongly to $e^{-iTA}$ as $H\to0$.

**Fractional regularity, $0<s<3$.** Set $b_j=h_j/K^{1/3}$, rearranged in decreasing order and padded by zeros. On any refining sequence ($H\to0$, no nesting required), take any subsequence on which $b_j\to c_j$ for each $j$. The limiting sequence is nonnegative and nonincreasing, with $\sum c_j^3\le1$. Define

$$\Phi_c(x)=\sum_j f(c_jx)+\frac{x^3}{12}\left(1-\sum_j c_j^3\right),\qquad C_s(c)=\max_{x>0}\frac{2|\sin(\Phi_c(x)/2)|}{x^s}.$$

Then $E_s/K^{s/3}\to C_s(c)$ along that subsequence. **Every** subsequential constant of a given sequence comes from such a coordinate limit, and every indicated profile $c$ is attainable by some sequence of meshes of duration $T$. The smallest limiting constant is $C_s((1,0,\ldots))$, with just one dominant normalized step; the largest is $C_s(0)$, when all normalized steps vanish. These are the only respective extremal profiles. Every intermediate constant occurs. In particular the rate $K^{s/3}$ is sharp even without a step-ratio bound.

**Saturation, $s\ge3$.** Independently of the limiting mesh profile,

$$\frac{E_s(\mathbf h)}K\ \longrightarrow\ \frac1{12}\sup_{r\ge0}\frac{r^3}{(1+r^2)^{s/2}}\qquad(H\to0).$$

The supremum on the right before multiplication by $1/12$ equals one at $s=3$. At $s>3$ it is attained at $r=\sqrt{3/(s-3)}$. For equal steps $K=T^3/N^2$; equal steps give the diffuse profile $c=0$, not the only possible profile on a nonuniform mesh.

## Depends on

- [Cayley transform of an operator](../../../../operator-theory/spectral-theory/cayley-transform/cayley-transform.md): with the convention $V(B)=(B-iI)(B+iI)^{-1}$, the time step is $-V(-hA/2)$, not $V(A)$ itself. The nonreal resolvent maps into $D(A)$, so the displayed product defining a step makes sense on the full space and is unitary.
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): at $s=1$ the specified domain norm is the usual graph norm of $A$. For general $s$ use the **specified** spectral weight $(1+r^2)^{s/2}$; replacing it by an equivalent graph norm need not preserve sharp constants.
- [Infinitesimal generator of a one-parameter unitary group](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md): the sign convention makes the exact time-$T$ operator $e^{-iTA}$. All steps use the same generator, so their spectral multipliers commute.

## Proof depends on

- [Runge–Kutta steps on the test equation multiply by a rational stability function](../../../../numerical-analysis/implicit-runge-kutta-methods/stability-function-of-a-runge-kutta-method.md): midpoint solves $v_{j+1}-v_j=-ih_j A(v_j+v_{j+1})/2$. Independently of whether $v_j$ is in the operator domain, $(v_j+v_{j+1})/2=(I+ih_j A/2)^{-1}v_j\in D(A)$ gives the step uniquely. At a real spectral value $r$ its factor is $(1-ih_jr/2)/(1+ih_jr/2)=\exp[-2i\arctan(h_jr/2)]$. Thus its total phase difference from the exact factor is $D(r)=\sum_j f(h_jr)$, and the chord between the two unit complex numbers has length $2|\sin(D(r)/2)|$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): spectral calculus identifies the weighted error norm with the ambient operator norm of $(Q_{\mathbf h}(A)-e^{-iTA})(I+A^2)^{-s/2}$: the last factor is an isometry from the ambient space onto the domain equipped with $\|\cdot\|_s$. The scalar weighted chord is even in $r$, so its supremum on $r\ge0$ is an upper bound. Conversely choose $A$ to be multiplication by $r$ on $L^2(0,\infty)$ on its maximal domain. The multiplier norm is its essential supremum, which is the displayed supremum by continuity and positive measure of every open interval. This is sharpness in operator norm, not an assertion of an extremizing vector. For $s=0$, $D(0)=0$ and $D$ grows continuously to infinity since each $f(hr)$ does; it passes through $\pi$. Hence the unweighted error is exactly two on this very same model, no matter how fine the mesh.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-theorem.md): differentiation gives $f'(x)=x^2/(4+x^2)$. In particular, for $x>0$,

$$\frac{f(x)}{x^3}=\int_0^1\frac{t^2}{4+x^2t^2}\,dt,\qquad 0\le g(x):=x^3/12-f(x)\le x^5/80.$$

The first ratio decreases strictly. The bound on $g$ follows by integrating $g'(x)=x^4/[4(4+x^2)]$. Thus $0\le D(r)\le Kr^3/12$ for $r\ge0$, and its difference from $Kr^3/12$ is at most $KH^2r^5/80$ since $\sum h_j^5\le H^2K$. Also $H^3\le K\le TH^2$, so $K\to0$ and $H\to0$ are equivalent at fixed duration.
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): the frequencies relevant for $0<s<3$ can grow like $K^{-1/3}$. Put $x=K^{1/3}r$. Then $E_s/K^{s/3}$ is the supremum of $2|\sin(\Phi_b(x)/2)|/(K^{2/3}+x^2)^{s/2}$, since $\sum b_j^3=1$. We now justify taking the mesh limit **inside the frequency supremum**. For each decreasing profile, $b_j\le j^{-1/3}$, and the same holds for any coordinate limit $c$ whose cubic sum is at most one by finite partial sums. Rewrite either phase as $x^3/12-\sum_j g(b_j x)$ or $x^3/12-\sum_j g(c_jx)$. For $0\le x\le L$ the tails past $J$ have the common bound

$$\sum_{j>J}g(b_jx)\le\frac{L^5}{80}\,b_{J+1}^2\sum_{j>J}b_j^3\le\frac{L^5}{80(J+1)^{2/3}},$$

and likewise for $c$. This proves locally uniform phase convergence under coordinate convergence and explains the residual cubic term in $\Phi_c$. Bounded coordinates allow a diagonal subsequence on which all converge. For the unregularized quotient with denominator $x^s$ both frequency tails are bounded uniformly: at $0<x\le\epsilon$ by $\epsilon^{3-s}/12$, and at $x\ge L$ by $2/L^s$. The same upper bounds apply with the larger regularized denominator. On $x\ge\epsilon$ the change of denominator changes the quotient by at most $sK^{2/3}\epsilon^{-s-2}$, by the scalar mean-value theorem. Thus the difference between $E_s/K^{s/3}$ and $C_s(b)$ tends to zero **uniformly over meshes** as $K\to0$. Local uniform convergence and the two tail bounds give $C_s(b)\to C_s(c)$. They also give the maximum in its definition: the quotient is continuous, vanishes at both ends and is positive somewhere since $\Phi_c$ increases from zero to infinity. The last fact follows from its nonnegative increasing summands: either the cubic coefficient is positive or at least one $c_j>0$. These arguments establish the claimed classification for a given sequence, taking a further diagonal subsequence if only the numerical errors were initially known to converge.

**Realizing profiles and comparing the extrema.** For any admissible $c$, start the $n$th finite list with $(1-1/(n+1))c_j$ for $j\le n$, omitting zeros. The unfilled cubic mass $\rho_n$ is strictly positive. Fill it with $M_n$ equal terms $(\rho_n/M_n)^{1/3}$, choosing $M_n$ large enough that each is at most $1/n$ and their sum is at least $n$. The resulting list has cubic sum one. Sorting preserves convergence of every fixed coordinate to $c_j$: each positive fixed coordinate eventually exceeds the equal fill entries, and beyond a finite positive support the fill coordinates vanish in the limit. Normalize the lengths to have sum $T$ by multiplying the list by $T$ divided by its sum. Its maximum length is at most $T/n$, and dividing back by $K^{1/3}$ recovers precisely the sorted list. This verifies realizability even when the limiting cubic sum is already one or the limiting list is empty.

For $0\le a\le1$, monotonicity of $f(x)/x^3$ gives $a^3 f(x)\le f(ax)\le a^3 x^3/12$. Hence for $x>0$,

$$ f(x)\le \Phi_c(x)\le x^3/12.$$

The lower inequality is strict unless the profile has a single entry one (any residual cubic mass or any $0<c_j<1$ gives strictness). The upper inequality is strict if any entry is positive. To compare the *errors*, fix a positive phase $v$ rather than assuming sine is monotone. Every phase function here is continuous and strictly increasing onto $[0,\infty)$; so $2|\sin(v/2)|/(\Phi_c^{-1}(v))^s$ is bounded between its values for the single-entry and diffuse profiles. The bounds are strict at phases with nonzero sine when the corresponding phase inequality is strict. Evaluating at the positive maximizing phase of the smaller of two compared maxima proves strictness of the ordering of maxima. The continuous family $c=(a,0,\ldots)$ for $0\le a\le1$ joins the two extrema, so every intermediate value is possible. If desired the maximal constant is $2\,24^{-s/3}\sin u/u^{s/3}$, where $u\cot u=s/3$ in $(0,\pi/2)$. Indeed $u=x^3/24$ for the diffuse profile; $u\cot u$ decreases from one to zero there, and beyond $\pi/2$ the numerator cannot exceed one while the denominator grows.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): pointwise at each fixed spectral value, $D(|r|)\le K|r|^3/12\to0$ and the chord is at most two. Dominated convergence of the squared chord against each vector’s finite spectral measure proves the strong-convergence assertion, despite the unweighted norm obstruction.

Finally for $s\ge3$ the same phase bound gives $E_s\le(K/12)\sup_{r\ge0}r^3(1+r^2)^{-s/2}$. For an explicit matching lower estimate set $L_r=Kr^3/12$. At each $r>0$, $2|\sin(D(r)/2)|\ge D(r)-D(r)^3/24$, and consequently

$$2|\sin(D(r)/2)|\ge L_r\left(1-\frac{3}{20}H^2r^2-\frac{L_r^2}{24}\right).$$

For $s>3$ take the fixed positive maximizer stated above, obtained by differentiating the weight times $r^3$; the two loss terms go to zero uniformly with $K$ since $H\le K^{1/3}$. At $s=3$ take $r=K^{-1/6}$. Then $H^2r^2\le K^{1/3}$ and $L_r^2=K/144$, while $r^3(1+r^2)^{-3/2}\to1$. These bounds prove the saturation limit for all refining meshes without a comparability condition on their lengths.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=103), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.6, (2.105) and Theorem 2.26, printed pp. 91–92, for the Cayley transform, its isometry and the unitary case of a self-adjoint operator; §5.1, Theorem 5.1(i), printed pp. 145–146, for the unitary group. The midpoint phase error, the sharp weighted norms, classification and realization of mesh limits, extremal constants and saturation laws are deductions here.
