# The cofiber formula for a sequential colimit of spectra

Let $X_0\xrightarrow{f_0}X_1\xrightarrow{f_1}\cdots$ be a coherent sequence of spectra, and let $W=\bigvee_{n\ge 0}X_n$. Write $j_n:X_n\to W$ for the wedge inclusions, and let $s:W\to W$ be induced by $s j_n=j_{n+1}f_n$. The sequential colimit is the cofiber of $1-s:W\to W$, with structure maps induced by the $j_n$. In particular, for every finite spectrum $K$ and integer $q$ the stage maps induce an isomorphism

$$
\operatorname{colim}_{n\ge 0}[\Sigma^q K,X_n]\;\xrightarrow{\;\cong\;}\;[\Sigma^q K,\operatorname{colim}_{n\ge 0}X_n].
$$

## Proof sketch

For any target $Y$, mapping out of the wedge gives the product of mapping spaces $\prod_n\operatorname{Map}(X_n,Y)$. A map from the cofiber into $Y$ consists of such a tuple together with a nullhomotopy after precomposing with $1-s$. In the mapping spaces of spectra this is equivalent to the homotopy equalizer of the identity and the shift obtained by precomposing each next component with $f_n$. The sequential-limit formula identifies this with $\lim_n\operatorname{Map}(X_n,Y)$, using the given coherent sequence. This proves the colimit formula with the displayed stage maps, not a universal property in the ordinary homotopy category.

The functor $[\Sigma^qK,-]$ carries wedges to direct sums: for a shifted sphere this is the wedge property of stable homotopy groups, and the long exact sequences for a cofiber and the retract identities extend it to finite spectra. Apply this in degrees $q$ and $q-1$ to the telescope cofiber sequence. On each direct sum the map induced by $1-s$ is injective: a vector in its kernel vanishes in coordinate zero and then in each successive coordinate. Its cokernel is the direct limit, since the relation for the $n$th summand identifies an element with its image in the next summand. The long exact sequence identifies this cokernel with the displayed group via the stage maps.

## Depends on

- [The category of spectra](spectra.md)
- [Finite spectra](finite-spectra.md)

## Proof depends on

- [Homotopy groups of a spectrum](stable-homotopy-groups.md)
- [Stable exactness and long exact sequences](../../homotopical-algebra/model-category-development/stable-exactness.md)

## Expansion

- For every integer $q$, show that maps from $\Sigma^q\mathbb S$ into a countable wedge are the direct sum of the maps into its summands, via the wedge inclusions. Extend this comparison to $\Sigma^qK$ by the long exact sequences for finite cell attachments and by retracts.
- For the tower $\operatorname{Map}(X_n,Y)$, identify the coherent limit cone with the homotopy equalizer of the identity and the shift on the countable product, with projections and successor paths induced by $f_n$. Identify that equalizer over the product with the zero fiber of the difference by translation in the grouplike mapping spaces. Under the resulting cofiber comparison the $n$th stage map is the wedge inclusion followed by the cofiber map.

## Sources

- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Appendix A.5, equations (A.5.1)–(A.5.2) and (A.5.6)–(A.5.7), for the wedge difference map, telescope cofiber and direct-limit calculation.
- Mark Hovey, John H. Palmieri and Neil P. Strickland, [*Axiomatic Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/axiomatic.pdf), Memoirs of the AMS 128 (1997), no. 610, Theorem 2.1.3(d) for finite spectra being small and Definition 2.2.3 and the proof of Proposition 2.2.4(d) for the telescope calculation.
- Jacob Lurie, *Kerodon*, [Proposition 7.6.5.16 (03J0)](https://kerodon.net/tag/03J0), for the sequential limit as the homotopy equalizer; apply it to the tower of mapping spaces.
