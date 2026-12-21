# A small-time operator-norm dichotomy for unitary evolution

Let $A$ be a self-adjoint operator on a separable complex Hilbert space and put $U(t)=e^{-itA}$. The group is continuous on every vector, but its distance from the identity in operator norm obeys the following dichotomy:

- If $A$ is bounded, put $M=\|A\|$. For $|t|M\le\pi$, one has $\|U(t)-I\|=2\sin(|t|M/2)$. In particular the group is norm-continuous and $\lim_{t\to0}\|U(t)-I\|/|t|=M$.
- If $A$ is unbounded, there exist positive times $t_j\downarrow0$ for which $\|U(t_j)-I\|=2$ for every $j$. In particular $\limsup_{t\to0}\|U(t)-I\|=2$.

Consequently norm continuity at even one time is equivalent to boundedness of the generator. The second alternative concerns a sequence of times, not every nonzero time.

## Depends on

- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md): the Hamiltonian convention is $Ax=i\lim_{h\to0}(U(h)x-x)/h$ on its domain; continuity of each orbit need not be uniform over the unit ball (it is uniform exactly when the generator is bounded).
- [Essential range](../../../integral-and-multiplication/multiplication-operators-on-l/essential-range.md): every neighborhood of a value in the essential range has a preimage of positive measure.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in the multiplication model $A$ acts as a real measurable function $a$ on its maximal domain, and spectral calculus represents $U(t)-I$ by $e^{-ita}-1$. A bounded symbol gives an everywhere-defined bounded generator; conversely, an unbounded essential range forces unbounded action by testing unit vectors supported where $|a|$ is large.
- [Norm of an L² multiplication operator with measurable multiplier](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): the norm of the difference is the essential supremum of $2|\sin(ta/2)|$. In the bounded case $M$ is the essential supremum of $|a|$. On $[0,M]$ the function $r\mapsto2\sin(|t|r/2)$ is continuous and nondecreasing if $|t|M\le\pi$. It therefore takes the essential supremum to the stated value (if $M=0$, the group is the identity). In the unbounded case choose essential-range values $\lambda_j$ with $0<|\lambda_j|\uparrow\infty$ strictly: almost all symbol values lie in the essential range, since its open complement has a countable cover by intervals with null preimages. At $t_j=\pi/|\lambda_j|$ the continuous function $r\mapsto|e^{-it_jr}-1|$ takes its maximum $2$ at $\lambda_j$. Positive-measure preimages of every neighborhood imply its essential supremum is exactly two, even if $\lambda_j$ is not an eigenvalue.
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): the spectral exponential is a strongly continuous unitary group in both cases. Since $U(t+h)-U(t)=U(t)(U(h)-I)$, the norm of the difference is independent of the base time. The limit in the bounded case now follows from $\sin x/x\to1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i) and proof, printed pp. 145–146. The theorem gives strong continuity; the proof uses the multiplier $e^{-it\lambda}$. The exact norm in the bounded case and the distance-two sequence in the unbounded case are deductions obtained by taking its essential supremum instead of testing just one vector.
