# A nearest normal operator to a rank-one map in Hilbert–Schmidt norm

Let $u,v$ belong to a separable complex Hilbert space with inner product linear in its second variable. Set $Tx=\langle v,x\rangle u$. Among all normal Hilbert–Schmidt operators $N$ (those with $NN^*=N^*N$), the exact minimum squared error is

$$
\min_N\|T-N\|_{\rm HS}^2=\tfrac12\big(\|u\|^2\|v\|^2-|\langle v,u\rangle|^2\big).
$$

A minimizer has rank at most two. Choose $|z|=1$ so $z\langle v,u\rangle$ is real; if the inner product is zero, any phase works. Then one can take $N=\overline z\,(zT+(zT)^*)/2$. In particular a nonzero square-zero rank-one operator is at distance $\|T\|_{\rm HS}/\sqrt2$ from this set, whereas the distance vanishes for linearly dependent $u,v$. There is no assertion of uniqueness.

## Depends on

- [Rank-one infinite matrix](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-rank-one.md): in an orthonormal basis the entries of $T$ are $u_j\overline{v_k}$. If one vector is zero, the formula includes $T=0$.
- [Squared Hilbert–Schmidt norm of a matrix](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq.md): the squared norm is the sum of the squared moduli of all entries. In finite dimension this is the ordinary squared Frobenius norm.
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): all operators here are bounded and everywhere defined. The adjoint is taken for the indicated complex inner product and normality means commutation with that adjoint.

## Proof depends on

- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): a Hilbert–Schmidt $N$ is compact, as truncating its square-summable matrix converges in Hilbert–Schmidt norm, hence in operator norm. Apply the compact self-adjoint spectral theorem to $N^*N$. Its nonzero eigenspaces are finite dimensional (otherwise their orthonormal unit vectors have images with no convergent subsequence), and their orthogonal sum together with its kernel spans the space. If $N$ is normal, each eigenspace is invariant under both $N$ and $N^*$ and the kernel of $N^*N$ is killed by $N$.
- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): diagonalize the normal restriction on each of these finite-dimensional spaces. In the resulting orthonormal basis $N$ cannot cancel any off-diagonal entry of $T$. Write $A=\|u\|^2\|v\|^2$ and $r=\langle v,u\rangle$. Expanding squares yields $A+|r|^2=2\sum_j |u_jv_j|^2+\sum_{j<k}|u_jv_k+u_kv_j|^2$. For infinite sequences use finite truncations and pass to the limit, since both input vectors are square summable. Thus the diagonal energy captured by any such basis is at most $(A+|r|^2)/2$, and the error is at least $(A-|r|^2)/2$.
- [Hilbert–Schmidt norm of a rank-one matrix](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-hs-rank-one.md): the total energy is $A$. For the proposed minimizer, $zN$ is self-adjoint and its range lies in the span of $u,v$, so $N$ is normal of rank at most two. Set $B=zT$. Expanding $\|(B-B^*)/2\|_{\rm HS}^2$ in matrix entries gives $(A-\Re\sum_{j,k}B_{jk}B_{kj})/2$. This sum is $z^2(\sum_j u_j\overline{v_j})^2=z^2r^2$. The phase choice makes it $|r|^2$, proving attainment. Finally $T^2=rT$, giving the stated square-zero case.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=177), AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.6, (6.6), printed p. 160, and §6.3, Lemma 6.11, (6.19)–(6.20), p. 165. Compare the rank-one operator in §4.3, Problem 4.8, p. 139, where computing its modulus and the modulus of its adjoint is posed as an exercise. Teschl supplies the compact spectral decomposition and basis formula for the norm; the best normal approximation and its explicit minimizer are deductions.
