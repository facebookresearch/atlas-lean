# Two incommensurate times test commutation with a unitary evolution

Let $A$ be self-adjoint on a separable complex Hilbert space, $U(t)=e^{-itA}$, and $B$ a bounded linear operator. For $s,t>0$ with $s/t$ irrational, the following are equivalent:

1. $B$ commutes with both $U(s)$ and $U(t)$.
2. $B$ commutes with $U(r)$ for every real $r$.
3. $B D(A)\subseteq D(A)$ and $ABx=BAx$ for every $x\in D(A)$.

For one fixed sample $t>0$, commutation with $U(t)$ suffices if the spectrum of $A$ lies in an interval of length strictly less than $2\pi/t$. The strict bound cannot be replaced by a non-strict bound in general. Without a spectral restriction, two times with rational ratio need not suffice either.

## Depends on

- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md): the sign convention for the generator is $Ax=i\lim_{h\to0}(U(h)x-x)/h$ on its domain.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md): boundedness of $B$ permits passage through limits of individual vectors; no norm continuity in time is assumed for the group.

## Proof depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): commutation passes to integer powers, including inverses, hence to $U(ms+nt)$ for all integers $m,n$. These sample times form a dense subgroup of the line: partition $[0,t)$ into $N$ equal cells and consider the residues of $0,s,\ldots,Ns$ modulo $t$. Two are in one cell and are distinct by irrationality; their absolute difference is a positive subgroup element $h_N<t/N$. Integer multiples of $h_N$ approximate any real time to within $h_N$. Strong continuity on $x$ and $Bx$ gives 1 ⇒ 2. The converse is immediate. Applying $B$ to the difference quotient of $x\in D(A)$ shows that the quotient of $Bx$ also converges and gives $ABx=BAx$, proving 2 ⇒ 3.
- [Uniqueness for the abstract Schrödinger initial value problem](unique-solution-of-the-abstract-schrodinger-equation.md): under 3 and for $x\in D(A)$, both $BU(r)x$ and $U(r)Bx$ solve the same norm-differentiable initial-value problem with initial vector $Bx$. Uniqueness gives equality on this dense domain; boundedness of both operators gives equality on the whole space.
- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): for the one-sample result the spectrum lies in a compact interval $I$ of the asserted length (take its closure), so $A$ is bounded. On $I$, $\lambda\mapsto e^{-it\lambda}$ separates points. Laurent polynomials in this character are a unital star algebra, hence uniformly approximate $\lambda\mapsto\lambda$ there. The spectral calculus sends these approximants to Laurent polynomials of $U(t)$ converging in norm to $A$. If $B$ commutes with $U(t)$, it commutes with these polynomials and their limit. For failure at equality put $A=\mathrm{diag}(0,2\pi/t)$ and take $B$ to exchange the two basis vectors. Then $U(t)=I$ but $AB\ne BA$. For commensurate samples $s=mh,t=nh$ with positive integers $m,n$, the same example with gap $2\pi/h$ makes both sampled operators the identity.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=149), AMS Graduate Studies in Mathematics 157 (2014), §4.2, Lemmas 4.5 and 4.9, (4.23) and (4.25), printed pp. 136–137, for the domain and all-time commutation criteria; §5.1, Theorem 5.1, pp. 145–146, for the group and its derivative. The reduction to two incommensurate times, the single-sample bandwidth bound and its sharpness examples are deductions.
