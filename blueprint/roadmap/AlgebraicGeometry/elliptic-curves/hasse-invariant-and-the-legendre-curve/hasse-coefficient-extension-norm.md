# The prime-power Hasse coefficient is a field norm

Let $p$ be an odd prime, $q=p^r$ with $r\ge1$, and $f\in\mathbb F_q[x]$ have degree at most three. Define $A_{p^s}=[x^{p^s-1}]f(x)^{(p^s-1)/2}$, using the same $f$ at each stage. Then

$$A_{p^{s+1}}=A_{p^s}A_p^{p^s}\quad(s\ge1),\qquad
A_q=\operatorname{Nm}_{\mathbb F_q/\mathbb F_p}(A_p).$$

## Proof sketch

Factor $f^{(p^{s+1}-1)/2}$ as $f^{(p^s-1)/2}\big(f^{(p-1)/2}\big)^{p^s}$. In characteristic $p$ the second factor has exponents divisible by $p^s$, with coefficients raised to the $p^s$ power. The exponent from the first factor must be congruent to $-1$ modulo $p^s$ and is at most $3(p^s-1)/2<2p^s-1$. Thus only the exponent $p^s-1$ contributes, paired with the $p^s(p-1)$ term of the second factor. Iterating the resulting identity gives the product of the Frobenius conjugates of $A_p$.

## Sources

- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Theorem V.4.1(a), proof, pp. 149–150, especially the recurrence on p. 150.
