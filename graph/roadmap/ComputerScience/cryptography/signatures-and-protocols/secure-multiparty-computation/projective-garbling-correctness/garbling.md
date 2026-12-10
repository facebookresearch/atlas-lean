# Garbling data

For an $n$-input circuit, one garbling consists of a public garbled
circuit, two input labels per input wire, and output decoding information. Only the selected
input labels, not the family of pairs, are supplied to evaluation.

## Sources

- M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, [full version of 1 October 2012 (ePrint 2012/265)](https://eprint.iacr.org/2012/265), §3.1 (a garbling is a garbled function, encoding data and decoding data) and §3.2 (projective encoding data holds a pair of tokens for each input bit); the typed form is derived here.
