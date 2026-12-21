# Projective garbling scheme

For fixed input and output counts, garbling a clear circuit
samples a public circuit, an input label pair on each input wire, and a decoder. Evaluation is
a deterministic function of just the public circuit and one label per input; decoding converts
its result, using the decoding information, to the output bits.

## Sources

- M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, [full version of 1 October 2012 (ePrint 2012/265)](https://eprint.iacr.org/2012/265), §3.1, with the encoding fixed to the projective selection of §3.2; derived here.
