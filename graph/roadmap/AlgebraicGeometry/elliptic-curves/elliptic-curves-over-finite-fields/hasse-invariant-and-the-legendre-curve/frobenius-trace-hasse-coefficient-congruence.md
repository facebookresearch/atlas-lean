# The Frobenius trace modulo p from the Hasse coefficient

Let $E$ over $\mathbb F_q$, $q=p^r$ for an odd prime $p$, have a model $y^2=f(x)$ with $f$ a separable cubic. For the Frobenius trace $a_q=q+1-\#E(\mathbb F_q)$, its image in $\mathbb F_q$ satisfies

$$a_q=[x^{q-1}]f(x)^{(q-1)/2}=
\operatorname{Nm}_{\mathbb F_q/\mathbb F_p}\big([x^{p-1}]f(x)^{(p-1)/2}\big).$$

The equality with the trace is a congruence modulo $p$, not an equality giving the full integer trace.

## Proof sketch

At each $x$, the number of affine points with that coordinate is $1+\chi(f(x))$, for the quadratic character extended by zero. Over $\mathbb F_q$, $\chi(z)=z^{(q-1)/2}$. Sum over $x$ and include the point at infinity. The constant term of the sum contributes zero in the field, and the only positive exponent divisible by $q-1$ in the degree range of the power is $q-1$; its power sum is $-1$. Thus $\#E(\mathbb F_q)=1-[x^{q-1}]f(x)^{(q-1)/2}$ in the field. Apply the trace definition and the coefficient norm identity.

## Depends on

- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)

## Proof depends on

- [The prime-power Hasse coefficient is a field norm](hasse-coefficient-extension-norm.md)
- [Point count from affine solutions](../point-counts-and-frobenius-traces/nat-card-point-eq-nat-card-affine-soluti.md)

## Sources

- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Theorem V.4.1(a), proof, pp. 149–150.
