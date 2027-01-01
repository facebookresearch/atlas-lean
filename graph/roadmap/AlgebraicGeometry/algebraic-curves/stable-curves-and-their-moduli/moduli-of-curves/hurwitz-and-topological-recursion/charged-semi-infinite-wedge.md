# Charged semi-infinite wedge and its operators

Let $A$ be a commutative $\mathbb Q$-algebra and $I=\mathbb Z+\tfrac12$. The semi-infinite wedge is the free $A$-module with basis $e_{k_1}\wedge e_{k_2}\wedge\cdots$, where the $k_i\in I$ are strictly decreasing and $k_i=n-i+\tfrac12$ for all sufficiently large $i$, for some $n\in\mathbb Z$. The integer $n$ is the charge. Equivalently, the basis in charge $n$ consists of wedges $v_{\lambda,n}$ with occupied positions

$$
S_{\lambda,n}=\{\lambda_i+n-i+\tfrac12:i\ge1\},
$$

where $\lambda$ is a partition extended by zeros. Write $v_n=v_{\varnothing,n}$ for the charge-$n$ vacuum. Write $\langle\cdot,\cdot\rangle$ for the symmetric $A$-bilinear pairing making this basis orthonormal.

For $k\in I$, the operator $\psi_k$ inserts $e_k$ in decreasing order, and $\psi_k^*$ removes $e_k$. Each operation has sign $(-1)^a$, where $a$ is the number of occupied positions strictly above $k$; insertion at an occupied position and removal at an unoccupied position give zero. These operators are transposes for the pairing. Normal ordering for an occupancy operator means subtracting its value on the charge-zero vacuum: $N_k=\psi_k\psi_k^*-\mathbf 1_{k<0}\,\mathrm{id}$, where $\mathbf 1_{k<0}$ is the indicator and $\mathrm{id}$ the identity operator. Thus the energy and quadratic diagonal operator are

$$
H=\sum_{k\in I}kN_k,\qquad F_2=\sum_{k\in I}\frac{k^2}{2}N_k.
$$

Both sums have finite support on each basis wedge, since its occupied set differs from that of $v_0$ at only finitely many positions. For $j\in\mathbb Z\setminus\{0\}$ define the current $\alpha_j=\sum_{k\in I}\psi_{k-j}\psi_k^*$. These sums are also finite on each basis wedge: sufficiently low source and destination positions are both occupied, and sufficiently high source positions are unoccupied. For a sequence $\mathbf x=(x_j)_{j\ge1}$ of formal times of weights $j$, define the vertex operators

$$
\Gamma_\pm(\mathbf x)=\exp\!\left(\sum_{j\ge1}x_j\alpha_{\pm j}\right)
$$

as formal series in the times. The currents and vertex operators preserve charge.

## Sources

- A. Okounkov, [*Toda equations for Hurwitz numbers*](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2000/0007/0004/MRL-2000-0007-0004-a010.pdf), Math. Res. Lett. 7 (2000), §2.5, pp. 450–451 (wedge vectors, $\Gamma_\pm$, and $F_2$); §2.6, p. 451 (charged vacua); §2.7, pp. 451–452 (vacuum normal ordering).
