<!-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. -->
# Mathematical source references

OEIS Foundation: https://oeis.org/A364173
Archived revision: 15. Sequence creator credit: _Peter Bala_, Jul 13 2023.

The mathematical descriptions below are freshly written. Closed propositions denote unproved records; reported answers and finite observations retain their stated limits. Bibliographic metadata and original source credits follow. Software notices apply to their code and do not assign a software license to source prose.

- `nine_two_three_halves_integral_supercongruence`: For primes p at least 5 and positive n and r, both exact rational ratios at n*p^r and n*p^(r-1) are integral, and their integer values are congruent modulo p^(3r). Integrality is retained in the unproved bundle.
  Source location: A364173, revision 15, comment[2]. Claim contribution: Not specified in the archived claim (proposer not specified).
  Integrality remains explicitly conjectural in archived comment[1]. The paper reports the congruence under integrality; this conditional report does not settle the retained bundle and is not an independently verified theorem here.

Source contributors by recorded location:

- Michael De Vlieger: comment[3]
- Peter Bala: author[0]

Bibliographic metadata:

- Tom Adamczewski, OEIS Open: How many conjectures can language models turn into theorems?, arXiv:2608.11941 [cs.AI], 2026. See p. 9 (proof, Appendix A).
- Jonathan W. Bober, Factorial ratios, hypergeometric series, and a family of step functions, arXiv:0709.1977 [math.NT], 2007. See also J. London Math. Soc. 79(2) (2009), 422-444..

Source and immutable code links:

- <https://arxiv.org/abs/0709.1977>
- <https://arxiv.org/abs/2608.11941>
- <https://doi.org/10.1112/jlms/jdn078>
- <https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_364173_conjecture_0.lean>
- <https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/364173_c75abb92.lean>
- <https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/364173_c75abb92.lean>
- <https://www.apache.org/licenses/LICENSE-2.0>

The archived source describes the even-index subsequence through a cited
integral sporadic factorial ratio. Full-sequence integrality remains conjectural
in its comment[1], so odd-index integrality remains part of the retained content.
The paper's conditional congruence report does not supply an unconditional
integrality-and-congruence theorem, and no proof certificate was independently
verified here.
