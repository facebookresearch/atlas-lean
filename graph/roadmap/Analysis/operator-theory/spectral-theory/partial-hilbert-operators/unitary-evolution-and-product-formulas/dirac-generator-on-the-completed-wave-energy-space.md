# A Dirac realization of the wave generator on the completed energy space

Let $A$ be a closed densely defined injective operator on a separable complex Hilbert space $X$, and put $H=A^*A$ and $Y=\overline{\operatorname{ran}A}$. Complete $D(A)$ for the norm $f\mapsto\|Af\|$, obtaining a Hilbert space $E$ with inclusion $j:D(A)\to E$. The isometry $jf\mapsto Af$ extends onto $Y$; denote it by $J$. On $E\oplus X$ the classical wave Hamiltonian $(jf,v)\mapsto(ijv,-iHf)$, initially for $f\in D(H)$ and $v\in D(A)$, has a self-adjoint closure $W$. Its full domain and action are

$$D(W)=\{(e,v):Je\in D(A^*),\ v\in D(A)\},\qquad W(e,v)=(ijv,-iA^*Je).$$

In fact $U(e,v)=(v,-iJe)$ is unitary onto $X\oplus Y$ and carries $W$ to $(v,y)\mapsto(A^*y,Av)$ on $D(A)\oplus(D(A^*)\cap Y)$. Thus $e^{-itW}$ gives a strongly continuous unitary wave evolution. It preserves $\|e\|_E^2+\|v\|^2$, which for displacement $f$ and velocity $v$ is $\|Af\|^2+\|v\|^2$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): the adjoint and product domains are part of the operators. In particular $D(H)$ consists of $f$ in $D(A)$ with $Af$ in $D(A^*)$.
- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md): both two-component spaces carry Hilbert sum norms, not maximum norms or tensor norms.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../polar-decomposition-of-closed-operators.md): $J$ is onto by completion and density of the range in $Y$. Write $A=V|A|$; since $A$ is injective, $V:X\to Y$ is unitary. Viewed as an operator $T:X\to Y$, $Tf=Af$ is closed and densely defined; its adjoint is $T^*=A^*|_{D(A^*)\cap Y}=|A|V^*$ by the adjoint identity. Thus the proposed $U$ is an isometric bijection and $U W(e,v)=(-iA^*Je,Av)$, the stated Dirac block applied to $U(e,v)$.
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md): in the coordinates $(v,V^*y)$ the block is $(v,z)\mapsto(|A|z,|A|v)$ on $D(|A|)\oplus D(|A|)$. Taking the sum and difference of the coordinates divided by $\sqrt2$ diagonalizes it as $|A|\oplus(-|A|)$. This is self-adjoint: testing the adjoint identity separately on $(v,0)$ and $(0,z)$ requires each adjoint-coordinate to lie in $D(|A|)$, since $|A|$ is self-adjoint. Hence the full transported $W$ is self-adjoint.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../separable-unbounded-spectral-multiplication.md): to verify the classical domain is a core, write $Je=Vz$ for $z\in D(|A|)$. In the spectral representation of $|A|$, truncate $z$ to spectral values in $[1/n,n]$, obtaining $z_n$. The zero spectral projection vanishes by injectivity, so $z_n\to z$ and $|A|z_n\to|A|z$ by square-integrable tail estimates. Dividing $z_n$ by its spectral variable on that band and setting it to zero elsewhere produces $f_n\in D(|A|^2)=D(H)$ with $Af_n=Vz_n$. Thus $(jf_n,v)\to(e,v)$ in the graph norm of $W$. This does not assume that every completed displacement is an original vector in $D(H)$.
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): the self-adjoint closure generates the norm-preserving flow. In particular, on classical wave data the phase coordinates obey $i(jf,v)^\prime=(ijv,-iHf)$ when $f^\prime=v$ and $v^\prime=-Hf$. Conversely the transported exponential solves this first-order system on its generator domain; by density its unitary extension is unique.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=161), AMS Graduate Studies in Mathematics 157 (2014), §5.1. Unitary realization of the wave evolution is posed as an exercise in Problem 5.4, pp. 149–150, for (5.8)–(5.10); compare the polar decomposition (4.35), p. 139, and the Dirac block in Problem 8.4, p. 215.
