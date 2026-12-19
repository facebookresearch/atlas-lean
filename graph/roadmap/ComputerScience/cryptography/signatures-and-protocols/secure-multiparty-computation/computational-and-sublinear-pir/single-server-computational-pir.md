# Single-server computational PIR from quadratic residuosity

Kushilevitz and Ostrovsky gave the first single-server private information retrieval scheme with communication $n^{\varepsilon}$ for every $\varepsilon > 0$, under the quadratic residuosity assumption, showing that replication is not needed.

**Theorem (Kushilevitz–Ostrovsky, 1997).** Assume the quadratic residuosity assumption holds. For every constant $\varepsilon > 0$ there is a single-server private information retrieval scheme for $n$-bit databases in which a user retrieves any chosen bit with total communication $O(n^{\varepsilon} \cdot \mathrm{poly}(k))$ bits, where $k$ is the security parameter, and the server's view is computationally independent of the retrieved index: for any two indices the distributions of the user's queries are computationally indistinguishable. Moreover, based on any homomorphic encryption scheme with suitable properties the same communication bound holds.

## Expansion

Arrange the database as a $\sqrt{n} \times \sqrt{n}$ matrix. The user sends one quadratic non-residue (for the desired column) and residues for the other columns; for each row, the server multiplies the squares or the elements according to the database bits, producing an element that is a residue exactly when the desired bit in that row is $0$. The user needs only the element of its row, and recursion on the vector of answers reduces communication to $n^{\varepsilon}$.

Key unstated prerequisites needed before this node is ready for formalization:

- The quadratic residuosity assumption and the homomorphism of the Goldwasser–Micali encryption.
- Private information retrieval schemes and their privacy notion.
- Recursive application of PIR to reduce communication.

## Depends on

- [Private information retrieval schemes](../../private-information-retrieval/pir-schemes.md)

## Proof depends on

- [Private information retrieval schemes](../../private-information-retrieval/pir-schemes.md)
- [Single-server and full-coalition PIR must send the whole database](../../private-information-retrieval/pir-single-server-lower-bound.md)

## Sources

- E. Kushilevitz and R. Ostrovsky, "Replication is not needed: single database, computationally-private information retrieval", Proc. 38th IEEE FOCS (1997), 364–373, [https://doi.org/10.1109/sfcs.1997.646125](https://doi.org/10.1109/sfcs.1997.646125) (main theorem on single-database computationally private information retrieval).
