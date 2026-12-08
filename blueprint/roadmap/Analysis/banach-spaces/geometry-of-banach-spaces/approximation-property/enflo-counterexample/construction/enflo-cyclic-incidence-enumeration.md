# Cyclic enumeration of the incidence sets

Given k,t,t_next with L=floor(k/t_next)≥1, enumerate pairs(j,qj+h modulo t) in {1,…,Lt_next} times Z/t, ordered by q≥0, then h=0,…,t−1, then j=1,…,Lt_next. Consecutive chunks of length t_next give the requested finite family N_s.

## Construction

Every chunk uses distinct j and has exactly t_next elements. Each full q-cycle visits every usable pair exactly once; a partial final cycle gives counts differing by at most1.

## Depends on

- [Admissible Enflo incidence data](enflo-incidence-data.md)

## Sources

- P. Enflo, A counterexample to the approximation problem in Banach spaces, Acta Mathematica130 (1973),309–317 — [source edition](https://doi.org/10.1007/BF02392270), Explicit lexicographic cyclic construction, printed pp316–317.
