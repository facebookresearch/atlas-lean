# Endpoint Lagrange identity for Sturm–Liouville expressions

**Lemma (Teschl, §9.1, (9.4), (9.5), and (9.7), p. 218).** On an open interval $I=(a,b)$, let $\tau f=r^{-1}(-(pf')'+qf)$, with $p,r>0$ almost everywhere, $q$ real, and $p^{-1},q,r$ locally integrable. Let $D_{\max}$ be its maximal domain in $L^2(I,r\,dx)$. For $u,v\in D_{\max}$ define the modified Wronskian at $x\in I$, using the locally absolutely continuous representatives, by

$$
W_x(u,v)=u(x)(pv')(x)-(pu')(x)v(x).
$$

For $f,g\in D_{\max}$, the limits $W_a(\overline{g},f)$ and $W_b(\overline{g},f)$ of $W_x(\overline{g},f)$ as $x$ approaches the respective endpoints from inside $I$ exist and are finite. They satisfy

$$
\int_a^b \overline{g}\,\tau f\,r\,dx-\int_a^b \overline{\tau g}\,f\,r\,dx
= W_a(\overline{g},f)-W_b(\overline{g},f).
$$

Integration by parts gives the identity on each compact subinterval. Both integrands are integrable on $I$ by Cauchy–Schwarz. Fixing one end of the compact subinterval and moving the other to $a$ or $b$ gives the corresponding finite Wronskian limit; taking both limits gives the displayed identity.

## Depends on

- [Maximal domain of a Sturm–Liouville expression](sturm-liouville-maximal-domain.md): the local regularity permits integration by parts, and the square-integrability conditions give integrable products.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §9.1, compact-interval Lagrange identity (9.4), modified Wronskian (9.5), and endpoint identity (9.7), p. 218.
