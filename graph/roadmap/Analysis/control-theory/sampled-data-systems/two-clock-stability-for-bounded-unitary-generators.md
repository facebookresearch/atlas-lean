# Recovering a bounded self-adjoint generator from two sampled transition operators

Fix the two sampling times $1$ and $\varphi=(1+\sqrt5)/2$. On a nonzero complex Hilbert space $H$, the transition operator for a bounded self-adjoint parameter $A$ is $U_A(t)=e^{-itA}$. Measure the discrepancy between the two sampled systems by

$$
 d(A,B)=\max\{\|U_A(1)-U_B(1)\|,\ \|U_A(\varphi)-U_B(\varphi)\|\}.
$$

Let $L_H(R)$ be the least constant in $\|A-B\|\le L_H(R)d(A,B)$ for all bounded self-adjoint $A,B$ on $H$ with $\|A\|,\|B\|\le R$. For every $R\ge\pi$,

$$
 \frac{R^2}{4\pi^2}\ \le\ L_H(R)\ \le\ 8\varphi^3 R^2.
$$

Both constants are absolute for these two clocks: they do not depend on $R$, $H$, the operators, or the discrepancy. The upper bound does not assume that $A$ and $B$ commute. The lower bound already holds for scalar multiples of the identity. Thus the samples identify every bounded self-adjoint $A$, but the quadratic order of the inverse Lipschitz constant on an expanding norm ball cannot be improved. This compares two systems through their full transition operators, not observations of a single initial state.

## Depends on

- [Zero-order-hold sampling of a linear time-invariant system](zero-order-hold-sampled-system.md): for an autonomous linear system the sampled transition is the exponential over one sampling interval. Here the state evolves with bounded operator $-iA$ and we observe the transition at each of two intervals.
- [The unitary exponential of a self-adjoint operator](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): for each parameter separately, $U_A(t+s)=U_A(t)U_A(s)$ and $U_A(-t)=U_A(t)^*$. For bounded $A$ these follow directly by multiplication and adjunction of its norm-convergent exponential series, also on a nonseparable space.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md): all norms are operator norms in the original state space; in particular a unitary has norm one. Bounds on $\|A\|$ and $\|B\|$ concern the continuous-time parameters, not the norm of either sampled transition.

## Proof depends on

- [First-order Taylor remainder bound for the exponential](../../operator-algebras/exponential-limits-and-the-lie-trotter-formula/norm-exp-sub-one-sub-id-le.md): first obtain a local inverse estimate at a short time. For a bounded self-adjoint $C$, the exponential series gives $U_C(h)=I-ihC+O(h^2\|C\|^2 e^{|h|\|C\|})$ in norm. The group law gives $U_C^\prime(s)=-iC U_C(s)$ in norm, so $\|U_C(s)-I\|\le |s|\|C\|$ by integration and unitarity.
- [Duhamel's formula (variation of constants)](../../ordinary-differential-equations/duhamel-variation-of-constants.md): put $D=A-B$. Differentiating the ordered product $U_A(\tau(1-u))U_B(\tau u)$ in the real variable $u$ and integrating from zero to one gives

$$
 U_A(\tau)-U_B(\tau)=-i\tau\int_0^1 U_A(\tau(1-u))D U_B(\tau u)\,du.
$$

No factors from different systems have been interchanged. Subtract $D$ from the integrand. The norm of the difference is at most $(|\tau|(1-u)R+|\tau|uR)\|D\|$ by adding and subtracting $D U_B(\tau u)$. Thus for $0<|\tau|R\le1/2$ we have $\|U_A(\tau)-U_B(\tau)\|\ge |\tau|(1-|\tau|R)\|D\|\ge |\tau|\|D\|/2$.
- [Odd-indexed Fibonacci numbers times the golden ratio](../../../NumberTheory/digits-numeration/numeration-automatic/numeration-by-fibonacci-and-pell-numbers/fib-odd-mul-golden-ratio.md): let $F_0=0,F_1=1,F_{k+2}=F_{k+1}+F_k$. The sample times can generate the signed time $\tau_k=F_k\varphi-F_{k+1}=(-1)^{k+1}\varphi^{-k}$ for $k\ge1$: the formula holds at $k=1$ and $\tau_{k+1}=-\tau_k/\varphi$ since $\varphi-1=1/\varphi$. These are the convergent errors for $[1;1,1,\ldots]$: the truncations start at $1$ and iteration $x\mapsto1+1/x$ gives $F_{k+1}/F_k$. In particular the denominators grow by a factor at most two, and $F_k\le\varphi^{k-1}$ for $k\ge1$ by induction using $\varphi^2=\varphi+1$. These explicit scale and error bounds, not irrationality alone, give the quadratic order.
- [Telescoping estimate for differences of powers in a normed ring](../../operator-algebras/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md): choose the least $k\ge1$ for which $R\varphi^{-k}\le1/2$. For $R\ge\pi$, $k>1$ and $\varphi^k<2\varphi R$ by minimality. The group law expresses $U_A(\tau_k)=U_A(\varphi)^{F_k} U_A(1)^{-F_{k+1}}$, and similarly for $B$. For any unitaries $V,W$, telescoping gives $\|V^m-W^m\|\le |m|\|V-W\|$ for integer $m$: for negative powers apply the positive-power estimate to their adjoints. Subtracting the two products therefore bounds $\|U_A(\tau_k)-U_B(\tau_k)\|$ by $(F_k+F_{k+1})d(A,B)$. The short-time estimate gives $\|D\|\le2\varphi^k F_{k+2}d(A,B)\le2\varphi^{2k+1}d(A,B)\le8\varphi^3R^2 d(A,B)$. For arbitrary two bounded parameters with identical data one can enlarge $R$ to contain both and to be at least $\pi$, proving uniqueness.
- [Binet's formula for Fibonacci polynomials](../../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/fib-binet.md): for the lower bound use the same integer recurrence (the Fibonacci polynomials at $X=1$) on the largest index $j\ge2$ such that $\pi F_j\le R$. This exists for $R\ge\pi$ and $R<\pi F_{j+1}\le2\pi F_j$. Take $A=\pi F_j I$ and $B=-\pi F_j I$. The first samples are identical, while the second samples differ by $2|\sin(\pi\varphi F_j)|=2|\sin(\pi\tau_j)|\le2\pi\varphi^{-j}$. Their discrepancy is nonzero by irrationality. Dividing the parameter separation $2\pi F_j$ by this discrepancy gives at least $F_j\varphi^j\ge F_j^2>R^2/(4\pi^2)$. The bounded jumps between Fibonacci denominators ensure such a pair for every large $R$, not just a subsequence.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i), printed pp. 145–146, for the forward one-parameter unitary group. The two-clock inverse estimate, the use of Fibonacci sample combinations, and the matching lower order for the inverse Lipschitz constant are deductions here.
