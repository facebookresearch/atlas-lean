# Equivalent conditions for a topos to be Boolean

For an elementary topos $\mathcal E$ the following conditions are equivalent:

1. $\mathcal E$ is Boolean;
2. the negation $\neg:\Omega\to\Omega$ satisfies $\neg\neg=\mathrm{id}_\Omega$;
3. for every object $E$, the Heyting algebra $\mathrm{Sub}(E)$ is a Boolean algebra;
4. for every subobject $S\rightarrowtail E$, $\neg S\vee S=E$;
5. the maps $\mathrm{true}:1\to\Omega$ and $\mathrm{false}=\neg\circ\mathrm{true}:1\to\Omega$ induce an
   isomorphism $1+1\cong\Omega$.

## Depends on

- [Boolean topos](boolean-topos.md)
- [Subobject lattices in a topos are Heyting algebras](../generalized-elements-and-satisfaction/heyting-algebra-of-subobjects.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §VI.1, Proposition 1 and its proof.
