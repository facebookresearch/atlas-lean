# Overlap and balance estimates for the cyclic enumeration

For J=Lt_next and v=floor(number_of_chunks/(Lt))+1, each chunk meets a current block in at most1 point; two distinct chunks overlap in at most1+v t_next/t points. The normalized membership L1 error is at most2(1−J/k)+Lt/number_of_chunks.

## Proof sketch

Chunks in different j-intervals are disjoint. Otherwise common points satisfy(q1−q2)j=h2−h1 modulo t; successive solutions are separated by at least t/v. Membership counts on usable pairs differ by at most1, and unused pairs have relative mass1−J/k, giving the displayed balance bound.

## Depends on

- [Cyclic enumeration of the incidence sets](enflo-cyclic-incidence-enumeration.md)

## Sources

- P. Enflo, A counterexample to the approximation problem in Banach spaces, Acta Mathematica130 (1973),309–317 — [source edition](https://doi.org/10.1007/BF02392270), Overlap and membership verification, printed p317.
