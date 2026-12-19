# Correctness of Yao's four-row construction

Take a finite nonempty key type and sample the
wire coins uniformly. For every binary Boolean circuit, every supported garbling and every
input, evaluating on the projectively selected labels and decoding gives all the designated
clear output bits, provided decryption under the encryption keys recovers the label.

## Sources

- derived here, for the correctness condition of M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, [full version of 1 October 2012 (ePrint 2012/265)](https://eprint.iacr.org/2012/265), §3.1.
