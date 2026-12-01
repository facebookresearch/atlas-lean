# Changing the generator of a cyclic spectral model

Let $T$ be a bounded self-adjoint operator on a nonzero complex Hilbert space $H$. A vector $v$ is cyclic if the set $\{p(T)v:p\in\mathbb C[t]\}$ is dense in $H$. For the spectral projections $E(B)$ of $T$, the scalar measure of a vector $w$ is $\mu_w(B)=\|E(B)w\|^2$ on Borel sets $B\subseteq\mathbb R$. The projections add over disjoint countable unions after application to each vector, not necessarily in operator norm.

Fix a cyclic $v$ and use unitary spectral coordinates $U_v:H\to L^2(\mathbb R,\mu_v)$ with $U_vv=1$ and $U_vT=M_tU_v$, where $(M_tf)(t)=tf(t)$. In these coordinates $E(B)$ multiplies by $\mathbf 1_B$. For instance, $2v$ still generates all of $H$, but its measure is $4\mu_v$. By contrast, $E(B)v$ cannot generate any vector with nonzero coordinates outside $B$. The distinction is between changing the weight on a set and losing the set altogether.

## Expansion

- If $h=U_vw$, then $\mu_w(B)=\int_B |h|^2\,d\mu_v$. Here $h$ need only be square-integrable; multiplication by $h$ need not be a bounded operator on $L^2(\mu_v)$.
- In the coordinates $U_v$, the closed span of the polynomial orbit of $w$ consists exactly of the functions in $L^2(\mu_v)$ vanishing almost everywhere on $\{h=0\}$. Multiplication by $h$ takes $L^2(\mu_w)$ isometrically onto this subspace: the inverse divides by $h$ on $\{h\ne0\}$ and is set to zero elsewhere. The polynomials, dense in $L^2(\mu_w)$ because $\mu_w$ has compact real support, map to the polynomial multiples of $h$.
- Thus $w$ is cyclic precisely when $h\ne0$ almost everywhere for $\mu_v$, or equivalently when $\mu_w$ and $\mu_v$ have the same null sets.
- The closed support of the scalar measure of any cyclic vector is $\sigma(T)$, regarded as a subset of $\mathbb R$. This records which open sets have positive mass, not the values of the measure on all Borel sets.
- For bounded self-adjoint $T_j$ on complex Hilbert spaces $H_j$ with chosen cyclic vectors $v_j$ ($j=1,2$), there exists a unitary $W:H_1\to H_2$ satisfying $WT_1=T_2W$ and $Wv_1=v_2$ if and only if $\mu_{v_1}=\mu_{v_2}$ as measures on $\mathbb R$. Such a $W$ is unique: its values on $p(T_1)v_1$ are prescribed.
- Without the requirement $Wv_1=v_2$, the criterion for these two cyclic operators is mutual absolute continuity of the two measures. If $\rho=d\mu_{v_1}/d\mu_{v_2}$, then $f\mapsto\sqrt{\rho}\,f$ implements one such unitary from $L^2(\mu_{v_1})$ to $L^2(\mu_{v_2})$ when the measures are equivalent.

## Depends on

- [Scalar spectral measure of a vector](exists-spectral-measure.md): the measure on the complex spectrum is viewed on $\mathbb R$ by taking the real coordinate; self-adjointness makes the spectrum real.
- [Spectral resolution of a self-adjoint operator](../unbounded-self-adjoint-and-trace-class-operators.md): only its Borel spectral projections are needed here, in the bounded case.
- [Multiplication by an essentially bounded function on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)

## Proof depends on

- [Multiplication form of the bounded self-adjoint spectral theorem](bounded-self-adjoint-spectral-multiplica.md): the cyclic construction in the proof chooses $U_v$ by sending $p(T)v$ to $p$.
- [Stone–Weierstrass for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): on a compact subset of $\mathbb R$, complex polynomials separate points and are closed under conjugation, so they approximate continuous functions uniformly.
- [Radon–Nikodym representation for finite signed measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md): applied to a finite positive measure in the construction of the intertwiner.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics **99**, AMS, 2009, §3.1, pp. 88–91 (projection and scalar measures), pp. 92–94, especially (3.31)–(3.37) (cyclic coordinates); §3.2, pp. 100–102, (3.62)–(3.64) and Lemma 3.13 (support, change of vector and the equivalence criterion). The proof of the lemma identifies an intertwiner in coordinates by its value on $1$.
- F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–19, §1.6, pp. 54–56 (polynomial approximation on the real spectrum), §1.7, pp. 67–68, Proposition 1.55 (scalar weights and cyclic support). Exercise E.52(2), p. 148, worked on pp. 191–192, constructs the isometry on continuous functions and sends the coordinate multiplier to the given operator in the cyclic case.
- Roadmap context: [Tau Ceti, self-adjoint spectral theory, SA-B85](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/OperatorTheory/SelfAdjointSpectralTheory/README.md#L676-L725) asks for invariance of measure class and multiplicity under unitary equivalence. The unmarked criterion above is the case of one cyclic summand; Teschl supplies the mathematical reference.
