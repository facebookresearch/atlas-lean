# Suspension spectra of based CW cofiber sequences

Let $A\hookrightarrow X$ be the inclusion of a CW subcomplex, with a common basepoint that is a vertex of $A$, and let $q:X\to X/A$ collapse $A$ to the basepoint. Let $\Sigma^\infty:\mathcal S_*\to\mathrm{Sp}$ denote the **pointed** suspension-spectrum left adjoint to $\Omega^\infty$. The diagram

$$\Sigma^\infty A\longrightarrow\Sigma^\infty X\xrightarrow{\Sigma^\infty q}\Sigma^\infty(X/A)$$

is a cofiber sequence in spectra. More precisely, the comparison $\operatorname{cofib}(\Sigma^\infty(A\hookrightarrow X))\to\Sigma^\infty(X/A)$ induced by $q$ and the collapse on $A$ is an equivalence, natural in based maps of CW pairs.

## Proof sketch

Use the reduced mapping cone of $A\hookrightarrow X$ as a model of the pointed homotopy pushout of $X\leftarrow A\to *$. The cone-collapse comparison with the strict quotient must identify the pushout cocone, including its map out of $X$ and its nullhomotopy on $A$. With that comparison, $\Sigma^\infty\dashv\Omega^\infty$ carries this pushout to the cofiber square in spectra, since it also sends the pointed singleton to zero. The right edge is then $\Sigma^\infty q$.

## Depends on

- [CW complexes](../homotopy-theory/cw-complex.md)
- [The category of spectra](spectra.md)
- [Suspension spectra](suspension-spectra.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md)

## Expansion

Construct the based reduced mapping cone $C_i=X\cup_A CA$ and exhibit its cocone as the homotopy pushout of $X\leftarrow A\to *$. The contractible reduced cone $CA$ is a based CW subcomplex of $C_i$. Use the contractible-subcomplex collapse theorem (Hatcher, Proposition 0.17 and §4.3) to show that the **specified** based map $C_i\to C_i/CA=X/A$ is a homotopy equivalence. Its composite with $X\to C_i$ must be the quotient $q$, and it must send the cone nullhomotopy of $A\to X$ to the constant one. Use the construction for maps of CW pairs to obtain the natural pushout comparison. The homotopy extension property of $A\hookrightarrow X$ is an input to this argument, not the comparison itself. Apply the pointed suspension-spectrum adjunction to that cocone.

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, [author edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Proposition 0.17 (collapse of a contractible subspace with the homotopy extension property); §4.3, the cone-to-quotient equivalence and reduced cofibration sequence (2), pp. 398–399.
- M. Hovey, B. Shipley and J. Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* 13 (2000), 149–208, §1.3, §2.2 (the free level-zero functor $F_0=\Sigma^\infty$), and §3.4 (stable model structure).
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), 18 September 2017, proof of Proposition 1.4.4.4, part (2′), for the left adjoint to the pointed zeroth-space functor; [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected author edition, Proposition 5.2.3.5, for colimit preservation by that adjoint.
