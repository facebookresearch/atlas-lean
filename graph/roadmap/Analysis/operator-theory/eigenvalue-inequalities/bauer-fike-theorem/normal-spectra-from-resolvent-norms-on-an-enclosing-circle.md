# Normal spectra from resolvent norms on an enclosing circle

Let $0\le r<R$ be known. A bounded normal operator $A$ on a nonzero complex Hilbert space has spectrum in $B_r=\{a\in\mathbb C:|a|\le r\}$. At each labeled point of the enclosing circle observe just the **operator norm**

$$m(\theta)=\|(A-Re^{i\theta}I)^{-1}\|,\qquad 0\le\theta<2\pi.$$

There is no information about which directions approach the operator norm. The following test gives the exact range of such functions and two compact sets $F\subseteq M$. The possible spectra are precisely the compact $K$ with $F\subseteq K\subseteq M$, if arbitrary Hilbert dimension is allowed. Thus $F$ is a single **least** spectrum, not just an intersection of candidates that might itself be infeasible. No recovery of spectral multiplicities or of the operator on a labeled space is asserted.

**Test and reconstruction.** Require $m$ finite, positive, continuous and $2\pi$-periodic. Put $D=m^{-2}$ and require $\theta\mapsto D(\theta)-Rr\theta^2$ to be concave on the real line, using the periodic lift of $D$. Define

$$M=\{a\in B_r: |Re^{i\varphi}-a|^2\ge D(\varphi)\ \text{for every }\varphi\}.$$

Equivalently, cut out from $B_r$ all **open** discs of radii $\sqrt{D(\varphi)}$ about the observation points. At every angle where $D$ is differentiable, put

$$s=-\frac{D'(\theta)}{2R},\qquad a(\theta)=e^{i\theta}\big(R-\sqrt{D(\theta)-s^2}+is\big).$$

Require the radicand to be nonnegative and each $a(\theta)$ to belong to $M$. Define $F$ as the closure of all the resulting points. These tests are necessary and sufficient; no arbitrary choice of a contact at a nondifferentiable angle is needed.

For dimension exactly $d\ge1$, the test must also give finite $F$ of cardinality at most $d$; restrict the possible $K$ to those with at most $d$ points. In this regime the spectrum is identified if and only if $F=M$ or $|F|=d$. With no finite budget the criterion is just $F=M$. The reconstruction of $F$ is not continuous from uniform resolvent-norm data to Hausdorff distance, even for diagonal operators of the same dimension four and a fixed positive clearance $R-r$.

## Depends on

- [Approximate eigenvalue of an operator](../../spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue.md): here the spectrum is the set of complex $a$ for which $A-aI$ has no bounded everywhere-defined inverse. Approximate eigenvalues are witnessed by unit vectors $v_j$ with $(A-aI)v_j\to0$; the witnesses may vary with $a$ and need not be eigenvectors. We regard the complex plane as a Euclidean plane with scalar product $\operatorname{Re}(v\bar w)$.

## Proof depends on

- [Resolvent norm bound for a normal operator](norm-ring-inverse-sub-smul-one-le.md): write $K=\sigma(A)$. Since the bounded operators on our nonzero complex Hilbert space form a nonzero unital complex Banach algebra, $K$ is nonempty and compact by the [Spectral radius formula in a complex Banach algebra](../../../operator-algebras/spectral-radius-formula.md) (only its nonemptiness and compactness statement is used). Take $z$ outside $K$. The linked normal-operator bound gives $\|(zI-A)^{-1}\|\le 1/\operatorname{dist}(z,K)$. For the reverse inequality, if $0<|z-w|<1/\|(zI-A)^{-1}\|$, factoring $wI-A$ as the product of $zI-A$ and $I+(w-z)(zI-A)^{-1}$ makes it invertible by the norm-convergent geometric series. Thus the open disc of this radius centered at $z$ misses $K$, which gives the reverse bound. The two resolvent sign conventions have the same norm. In particular the **equality**, not only an enclosure, converts the readings into $D(\theta)=\min_{a\in K}|Re^{i\theta}-a|^2$.

For a fixed point $a$ let $d_a(\theta)=R^2+|a|^2-2R\operatorname{Re}(ae^{-i\theta})$. This smooth squared distance has second derivative at most $2Rr$ if $a\in B_r$. Each $d_a-Rr\theta^2$ is therefore concave, and their pointwise infimum is concave by the defining chord inequality. Compactness and continuity, or the one-Lipschitz property of ordinary distance to a closed set, give continuity of the record. Positivity and finiteness follow from $R>r$. For any data satisfying the concavity test, differentiability angles are dense: on compact subintervals of the real line a finite concave function has finite nonincreasing one-sided slopes, with the left slope at least the right. Distinct gaps between these slopes have disjoint interiors and each contains a rational, so the exceptional set is countable. Adding back the smooth quadratic does not change it.

At a differentiability angle, any nearest $a\in K$ satisfies $d_a=D$ there and $d_a-D\ge0$ everywhere. Hence $d'_a=D'$ there. Write $ae^{-i\theta}=v+is$. Then $d'_a=-2Rs$ and $(R-v)^2+s^2=D$. The strict interior prior $v\le r<R$ forces the **minus** branch for $v$, so this nearest point is unique and is exactly the displayed $a(\theta)$. It avoids every excluded disc since it belongs to $K$. Every compatible spectrum must therefore contain the same $F$ and must lie in $M$.
- [Spectrum of a normal operator equals its approximate point spectrum](../../spectral-theory/approximate-point-spectrum/mem-spectrum-iff-is-approximate-eigenval.md): conversely, suppose all tests pass. Because the differentiability set is dense and $M$ is closed in the compact prior disc, $F$ is nonempty compact and contained in $M$. At every differentiability angle the reconstructed point lies at exactly the prescribed distance. Every point of $F$ satisfies the inequalities defining $M$, so $\operatorname{dist}(Re^{i\theta},F)=\sqrt{D(\theta)}$ there. Both sides are continuous, proving equality everywhere. Enlarging $F$ by any points of $M$ preserves all distances, and taking $K=M$ in particular establishes that the largest set is feasible, once the spectral realization is checked.

For any nonempty compact intermediate $K$, choose a countable dense sequence in it and use its elements as diagonal entries on $\ell^2$. The resulting bounded diagonal operator is normal. Outside $K$ the reciprocal shifted entries form a bounded diagonal inverse. Each point of $K$ is approximated by diagonal entries (or is itself an entry), hence is an approximate eigenvalue witnessed by coordinate vectors and belongs to the spectrum. This realizes $K$ without any restriction on its shape or interior. On a $d$-dimensional space a Hermitian diagonalization is not needed: the characteristic polynomial already bounds the number of spectral points by $d$, and conversely any $1\le |K|\le d$ is realized by listing its points on the diagonal and repeating entries. If a point $w\in M\setminus F$ is available, adding just $w$ distinguishes two spectra unless a finite budget is already exhausted; these observations prove the budget and identifiability assertions.

**Failure of Hausdorff stability.** Use $R=1$, $r=1/2$, $a=1/8$, $b=\sqrt{2a-a^2}$ and the three fixed sites $B=\{a+ib,a-ib,-2a\}$. Compare four-dimensional diagonal matrices with fourth site $0$ or $\delta$, where $0<\delta<a$. All satisfy the same radius bound. A point $x+iy$ is at least as close to zero as to each fixed site precisely when

$$x\ge -a,\qquad ax+b|y|\le a.$$

Indeed these inequalities follow by subtracting squared distances and using $a^2+b^2=2a$. This region is a triangle with vertices $(1,0)$ and $(-a,\pm a(1+a)/b)$. The latter two have norm less than one (here $b=\sqrt{15}/8$), so the closed triangle meets the observation circle only at $1$. At $1$ the two nonreal sites and zero tie; their tangential coordinates are different. The derivative argument above implies $D$ cannot be differentiable there. Thus the least spectrum of the limiting record is a nonempty subset of $B$ and omits zero: merely making contact at one exceptional angle need not force a site.

For any $\delta$ as above, the fourth site is uniquely closest at $1$, at distance $1-\delta$; the distances to both nonreal sites are one. It stays uniquely closest on an open angular interval by strictness and finiteness, so it is in the least spectrum of the perturbed record. Moving the single site by $\delta$ changes every minimum distance by at most $\delta$, and all those distances are at least $1/2$. Taking reciprocals changes the profiles in uniform norm by at most $4\delta$. But $\operatorname{dist}(\delta,B)\ge1/4-\delta$ by the triangle inequality and the individual site moduli. Hence the Hausdorff distance between the two **least** spectra is at least $1/4-\delta$. This example concerns inverse recovery of the forced set; it does not contradict forward continuity of the distance profiles.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=95), AMS Graduate Studies in Mathematics 157 (2014), §2.4, (2.69)–(2.71), printed p. 83, for the resolvent set, spectrum and resolvent; Theorem 2.16, (2.91), printed pp. 85–86, for the general lower bound on resolvent norm. The equality in the normal case is justified above using the linked upper bound. The range test on an enclosing circle, the least and largest compatible spectra, intermediate realizations, dimension criteria and finite-site instability are deductions here.
