# Two-determinant calculation of a distance signature

For a supplied square table in
standard finite coordinates, compute its determinant and its cofactor sum by Bird's algorithm
on the table and its all-ones shift. This requires neither cofactors one at a time nor inversion.

## Sources

- Choudhury and Khare, [Lemma 0.1, p. 2](https://arxiv.org/pdf/2309.08691v1#page=2), for the all-ones shift. The two determinant evaluations use Mathlib’s implementation of Bird’s division-free algorithm.
