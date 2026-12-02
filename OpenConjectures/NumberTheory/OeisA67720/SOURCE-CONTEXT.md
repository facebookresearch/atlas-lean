<!-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. -->
# Mathematical source references

OEIS Foundation: https://oeis.org/A067720
Archived revision: 18. Sequence creator credit: _Benoit Cloitre_, Feb 05 2002.

The mathematical descriptions below are freshly written. Closed propositions denote unproved records; reported answers and finite observations retain their stated limits. Bibliographic metadata and original source credits follow. Software notices apply to their code and do not assign a software license to source prose.

- `prime_successor_of_totient_square_identity`: Chosen affirmative answer: the totient-square identity forces k+1 to be prime, with k=8 explicitly excluded.
  Source location: A067720, revision 18, comment[1]. Claim contribution: Ralf Stephan (signed contribution).

Source contributors by recorded location:

- Amiram Eldar: mathematica[0]
- Benoit Cloitre: author[0]
- Michel Marcus: program[0]
- Ralf Stephan: comment[1]

Bibliographic metadata:

- Amiram Eldar, Table of n, a(n) for n = 1..10000

Source and immutable code links:

- `/A067720/b067720.txt`
- <https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Isolated/OeisA67720.prime_add_one_of_a.lean>
- <https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Sources/OEIS/67720.lean>
- <https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/67720.lean>
- <https://www.apache.org/licenses/LICENSE-2.0>

The referenced subset A070689 requires both the successor and quadratic successor
to be prime. Under the retained totient identity, primality of the successor
forces primality of the quadratic successor. Thus the retained conclusion
expresses the source's additional-value question. The definition is archived
from revision 30; the bridge uses the canonical totient characterization of primes.

Additional provider source: <https://oeis.org/A070689>.
Source creator credit: Robert G. Wilson v. Recorded contributors: Ely Golden,
Harvey P. Dale and Charles R Greathouse IV. Table credit: Amiram Eldar,
with the stated initial terms supplied by Zak Seidov.
Provider source links: `/A070689/b070689.txt` and <http://oeis.org/LICENSE>.
