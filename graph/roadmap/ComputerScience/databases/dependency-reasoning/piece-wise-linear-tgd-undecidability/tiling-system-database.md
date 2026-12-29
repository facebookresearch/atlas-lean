# Database of a tiling system

Let $\mathbb T=(T,L,R,H,V,a,b)$ be a tiling system. Use a different constant for each tile, written like the tile itself. The finite database $D_{\mathbb T}$ consists of exactly the following facts:

- $\mathrm{Tile}(t)$ for $t\in T$, $\mathrm{Left}(t)$ for $t\in L$ and $\mathrm{Right}(t)$ for $t\in R$;
- $H(t,u)$ for $(t,u)\in H$ and $V(t,u)$ for $(t,u)\in V$, in left-to-right and top-to-bottom order respectively;
- $\mathrm{Start}(a)$ and $\mathrm{Finish}(b)$.

The last two facts are present even if $a=b$. The border sets are disjoint but either may be empty. Neither distinguished tile is required to belong to $L$ in the input.

**Encoding convention for these pages.** Rename the tiles by distinct natural numbers, using the same names throughout the system and as database constants. Encode a natural number by its binary digits (most significant first, no leading zeros, zero written as $0$), each preceded by a $1$, followed by a single $0$ terminator. A list begins with its length in this code; a tuple concatenates the codes of its entries. List each finite set once in increasing lexicographic order, without repetition.

Encode a system by the five lists $T,L,R,H,V$ followed by $a,b$. Encode a database by its lists of tuples in the order $\mathrm{Tile},\mathrm{Left},\mathrm{Right},H,V,\mathrm{Start},\mathrm{Finish}$. For a larger fixed schema append the remaining relations in a fixed order. An empty relation has a list of length zero. Only valid encodings of the respective objects are inputs. For natural-number codes, prefix the entire bitstring by a single $1$ and read the result in binary. The manuscripts specify the facts, not this bit convention.

## Depends on

- [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md)
- [Schema](../../conjunctive-queries-and-join-processing/conjunctive-queries/schema.md)
- [Database instance](../../dependencies-and-the-chase/instance.md)
- [Self-delimiting form of a bitstring](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/delimit.md)

## Proof depends on

None.

## Sources

- G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, [Oxford accepted manuscript for TODS (2022)](https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415), §2, p. 5 (constants, facts and databases), and §5, p. 22 (tiling systems and the display defining $D_{\mathbb T}$).
- The same authors and title, [Oxford accepted manuscript for PODS (2019)](https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8), §5, p. 10 (tiling systems and database).
