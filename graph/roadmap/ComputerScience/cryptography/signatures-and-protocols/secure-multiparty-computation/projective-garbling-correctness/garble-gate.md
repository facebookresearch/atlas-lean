# Point-and-permute gate construction

Let $f$ be a binary Boolean gate function. For each
pair of clear input bits $a$ and $b$, use the keys in their input labels to encrypt the output
label for $f(a,b)$ and store the ciphertext in the row selected by their input pointers.

## Sources

- D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party Computation*, [version of 11 June 2022](https://securecomputation.org/docs/pragmaticmpc.pdf), §3.1.2, Figure 3.1, step 2(b), with the encryption left abstract.
