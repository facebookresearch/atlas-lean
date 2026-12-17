# Changing the generator of a cyclic spectral model

Let $T$ be a bounded self-adjoint operator on a nonzero complex Hilbert space $H$. A vector $v$ is cyclic if the set $\{p(T)v:p\in\mathbb C[t]\}$ is dense in $H$. For the spectral projections $E(B)$ of $T$, the scalar measure of a vector $w$ is $\mu_w(B)=\|E(B)w\|^2$ on Borel sets $B\subseteq\mathbb R$. The projections add over disjoint countable unions after application to each vector, not necessarily in operator norm.

Start with a cyclic vector $v$. Its spectral coordinates are fixed by sending $v$ to the constant function $1$ and polynomial multiples of $v$ to the same polynomials as functions of the real spectral variable. Changing the generator need not preserve the measure: $2v$ is still cyclic, but its measure is $4\mu_v$. The orbit of $E(B)v$ always stays in $E(B)H$: every polynomial in $T$ commutes with $E(B)$. If $\mu_v(\mathbb R\setminus B)>0$, then $(I-E(B))v\ne0$, so $E(B)H$ is a proper subspace and $E(B)v$ is not cyclic.

For two such operators with chosen cyclic vectors, a unitary intertwiner carrying one chosen vector to the other exists exactly when their scalar measures agree. If the generators need not be matched, the criterion is that the two measures have the same null sets.

## Expansion

- For cyclic $v$ there is a unique unitary $U_v:H\to L^2(\mathbb R,\mu_v)$ taking $p(T)v$ to the almost-everywhere class of $p$ for each complex polynomial $p$. In particular $U_vv=1$, $U_vT=M_tU_v$, and $U_vE(B)=M_{\mathbf 1_B}U_v$ for every Borel set $B$. Here $M$ denotes multiplication by the indicated function.

    The identity $\|p(T)v\|^2=\int |p|^2\,d\mu_v$ gives an isometry on the dense polynomial orbit. Its image is dense too. The finite measure $\mu_v$ is carried by the compact interval $K=[-\|T\|,\|T\|]$. First approximate an $L^2$ function by a smooth compactly supported function $g$, then approximate $g$ uniformly on $K$ by polynomials: the $L^2(\mu_v)$ error of this second step is at most $\sqrt{\mu_v(K)}$ times the uniform error. This proves existence and uniqueness of the unitary extension. On polynomial vectors $T$ corresponds to multiplication by $t$; the matrix elements of $E(B)$ are the same polynomial inner products integrated over $B$, so it corresponds to multiplication by $\mathbf 1_B$.

- In these coordinates, if $h=U_vw$, then $\mu_w(B)=\int_B |h|^2\,d\mu_v$. Here $h$ need only be square-integrable; multiplication by $h$ need not be a bounded operator on $L^2(\mu_v)$.
- The closed span of the polynomial orbit of $w$ corresponds under $U_v$ to the functions in $L^2(\mu_v)$ vanishing almost everywhere on $\{h=0\}$. Multiplication by $h$ takes $L^2(\mu_w)$ isometrically onto this subspace: the inverse divides by $h$ on $\{h\ne0\}$ and is set to zero elsewhere. The same two density steps as for $\mu_v$ apply to the finite measure $\mu_w$ on $K$, so polynomial multiples of $h$ are dense in this subspace.
- Thus $w$ is cyclic precisely when $h\ne0$ almost everywhere for $\mu_v$, or equivalently when $\mu_w$ and $\mu_v$ have the same null sets.
- The closed support of $\mu_v$ is $\sigma(T)$, viewed in $\mathbb R$. By the first outcome, $T$ has the spectrum of $M_t$. The bounded symbol equal to $t$ on $K$ and zero off $K$ represents the same multiplier. Its essential range is exactly the set of real points whose every neighbourhood has positive $\mu_v$-measure: the values assigned off $K$ contribute nothing. This identifies the spectrum but does not specify the mass of each Borel set.
- For bounded self-adjoint $T_j$ on complex Hilbert spaces $H_j$ with chosen cyclic vectors $v_j$ ($j=1,2$), there exists a unitary $W:H_1\to H_2$ satisfying $WT_1=T_2W$ and $Wv_1=v_2$ if and only if $\mu_{v_1}=\mu_{v_2}$. Necessity follows by intertwining the spectral projections. For sufficiency the two normalised coordinate maps have the same target, so take $W=U_{v_2}^{-1}U_{v_1}$. Its values on the dense orbit of $v_1$ give uniqueness.
- Without the requirement $Wv_1=v_2$, the two cyclic operators are unitarily equivalent if and only if $\mu_{v_1}$ and $\mu_{v_2}$ have the same null sets. For necessity, $Wv_1$ is another cyclic generator for $T_2$: its scalar measure equals $\mu_{v_1}$ and has the same null sets as $\mu_{v_2}$. The equivalence criterion is Teschl's Lemma 3.13.

## Depends on

- [Scalar spectral measure of a vector](exists-spectral-measure.md): the measure on the complex spectrum is viewed on $\mathbb R$ by taking the real coordinate; self-adjointness makes the spectrum real.
- [Spectral theorem for unbounded self-adjoint operators, and trace-class operators](../unbounded-self-adjoint-and-trace-class-operators.md): only its Borel spectral projections are needed here, in the bounded case.
- [Multiplication by an essentially bounded function on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): use $p=2$ on the real line, with $\mathbb C$ as a real normed target. The scalar measures are finite, in particular finite on compact sets.
- [Stone–Weierstrass for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): on $K$ the complex polynomials contain constants, separate points and are closed under conjugation. Uniform approximation on $K$ supplies the second density step.
- [Spectrum of a multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm.md): the finite measure is $\sigma$-finite and the coordinate is essentially bounded, so the multiplier's spectrum is its essential range.
- [Radon–Nikodym theorem for finite signed measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md): for the converse of the last outcome, regard the finite positive measure $\mu_{v_1}$ as a signed measure. Since $\mu_{v_1}\ll\mu_{v_2}$, it has a nonnegative density with respect to $\mu_{v_2}$; the reverse absolute continuity makes this density positive $\mu_{v_2}$-almost everywhere.
- [Spectral coordinates of a cyclic vector](spectral-coordinates-of-a-cyclic-vector.md)
- [Scalar spectral measure of a vector in cyclic coordinates](scalar-measure-in-cyclic-coordinates.md)
- [The scalar measure of a cyclic vector is supported on the spectrum](support-of-a-cyclic-scalar-measure.md)

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics **99**, AMS, 2009, §3.1, pp. 88–91 (projection and scalar measures), pp. 92–94, especially (3.33)–(3.34) on p. 93 (normalised cyclic coordinates and multiplication by spectral functions); §3.2, pp. 100–102, (3.62)–(3.64) and Lemma 3.13 (support, change of vector and equivalence). The lemma states both directions of the unmarked criterion; its proof gives necessity, and Problem 3.17 on p. 104 asks for the converse.
- F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–19, §1.6, pp. 54–56 (polynomial approximation on the real spectrum), §1.7, pp. 67–68, Proposition 1.55 (scalar weights and cyclic support). Exercise E.52(2), p. 148, worked on pp. 191–192, constructs the isometry on continuous functions and sends the coordinate multiplier to the given operator in the cyclic case.
- Roadmap context: [Tau Ceti, self-adjoint spectral theory, SA-B85](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/OperatorTheory/SelfAdjointSpectralTheory/README.md#L676-L725) asks for invariance of measure class and multiplicity under unitary equivalence. The unmarked criterion above is the case of one cyclic summand; Teschl supplies the mathematical reference.
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), online edition, version of February 12, 2009 (SHA-256 8dc8de0b58aa0a3fedfe594a345f9b5875322e5526ea581cb640a98d55b82818), read; published as Graduate Studies in Mathematics **99**, AMS, 2009.
