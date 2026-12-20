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

- [Resolvent norm bound for a normal operator](norm-ring-inverse-sub-smul-one-le.md): the upper bound $\|(zI-A)^{-1}\|\le1/\operatorname{dist}(z,\sigma(A))$.
- [Spectral radius formula in a complex Banach algebra](../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md): the spectrum is nonempty and compact (only this part is used).
- [Spectrum of a normal operator equals its approximate point spectrum](../../spectral-theory/approximate-point-spectrum/mem-spectrum-iff-is-approximate-eigenval.md): realizing a prescribed compact set as the spectrum of a diagonal operator.

## Expansion

A good expansion links:

- the equality $\|(A-zI)^{-1}\|=1/\operatorname{dist}(z,\sigma(A))$ for normal $A$ and $z\notin\sigma(A)$ (lower bound: Teschl, Theorem 2.16, (2.91), printed pp. 85–86);
- the concavity of $\theta\mapsto\operatorname{dist}(Re^{i\theta},K)^2-Rr\theta^2$ for nonempty compact $K\subseteq B_r$, and the differentiability of a concave function off a countable set;
- the unique nearest point $a(\theta)$ at a differentiability angle and the characterization of the compatible spectra as the compact $K$ with $F\subseteq K\subseteq M$;
- the realization of every nonempty compact set, and of every nonempty set of at most $d$ points in dimension $d$, as the spectrum of a diagonal normal operator;
- the four-dimensional diagonal example showing that $F$ is not Hausdorff-continuous in the data.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=95), AMS Graduate Studies in Mathematics 157 (2014), §2.4, (2.69)–(2.71), printed p. 83, for the resolvent set, spectrum and resolvent. The main result is derived here.
