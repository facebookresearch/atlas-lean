# Composing two Sullivan homotopies

If $f_0$ is Sullivan homotopic to $f_1$ and $f_1$ is Sullivan homotopic to $f_2$, with one fixed base map, then $f_0$ is Sullivan homotopic to $f_2$ relative to that base map.

## Proof sketch

The two homotopies give a map from the double cylinder $D$ to $A$, because they agree on the middle copy. Map the endpoint copies of $C_B(M)$ to copies0 and2 in $D$. Inductively the differential required for the image of a new suspension coordinate is a closed element of the double-cylinder difference ideal: its diagonal is zero and the map already respects earlier differentials. Contract that ideal to choose the image. This extends the endpoint maps to $C_B(M)\to D$. Composing with $D\to A$ gives the desired homotopy.

## Depends on

- [Sullivan homotopy relative to the base](source-cochain-algebra-homotopy.md)

## Proof depends on

- [The difference ideal in two consecutive cylinders](double-cylinder-difference-ideal.md)
- [The diagonal of a Sullivan cylinder](../cylinders-and-contractible-pairs/sullivan-cylinder-projection.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Corollary 3.4 and its obstruction/three-copy proof p284.
