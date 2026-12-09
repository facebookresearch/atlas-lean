# Local integrability of the logarithmic potential

A probability measure on the
complex plane with finite logarithmic moment `∫ log (1 + |w|) dμ(w) < ∞` has logarithmic potential
`Uμ(z) = -∫ log |z - w| dμ(w)` taking values in `(-∞, +∞]` and locally integrable
with respect to planar Lebesgue measure.

The moment condition is a finite nonnegative extended integral. The positive part of
`log |z - w|` has finite integral for every `z`, making the defining difference well-defined.
The potential is finite Lebesgue-almost everywhere; its real representative is locally
integrable. This finiteness clause retains the extended-valued meaning when using `EReal.toReal`.

## Sources

- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), Chapter 2, §2.8, Lemma 2.8.1, https://doi.org/10.1090/gsm/132; C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, §4.1, https://doi.org/10.1214/11-PS183.
