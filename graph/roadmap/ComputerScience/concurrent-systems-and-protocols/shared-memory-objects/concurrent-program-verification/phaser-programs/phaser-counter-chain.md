# Counter representation by a chain of phasers and tasks

Fix a concrete configuration at the end of a finite execution of a non-atomic phaser program. The type of each live task instance is the main definition for the initial instance and the definition named by the spawn that created that instance for every other instance. Thus the types are read from the execution, not from the remaining instruction sequences. Fix the live initial instance $t_0$ as controller, one of its local variables as the root variable, and a unit task type distinct from main with a parent parameter and a distinct child variable.

The chain representation of a nonnegative integer $n$ consists of distinct phasers $p_0,\ldots,p_n$ and distinct tasks $t_0,\ldots,t_n$. The live instances of the unit type are exactly $t_1,\ldots,t_n$. The controller's root variable refers to $p_0$. For each $1\le i\le n$, the parent and child variables of $t_i$ refer to $p_{i-1}$ and $p_i$, respectively. For each $0\le i<n$, the registrants on $p_i$ are exactly $t_i$ and $t_{i+1}$; on $p_n$ the sole registrant is $t_n$. A unit has no registrations other than its two chain registrations. The encoded integer is the number of unit instances, so zero has no unit instance and only the controller is registered to the root. The two-counter construction uses two distinct root variables, two distinct unit types, and disjoint sets of chain phasers, with the same controller. This predicate specifies the chain shape, not a simulation boundary: it imposes no further conditions on instruction sequences or numerical phases.

## Depends on

- [The non-atomic phaser control-reachability model](non-atomic-phaser-control-model.md)

## Proof depends on

None.

## Sources

- Zeinab Ganjei, Ahmed Rezine, Ludovic Henrio, Petru Eles and Zebo Peng, "On Reachability in Parameterized Phaser Programs", TACAS 2019, Part I, doi:10.1007/978-3-030-17462-0_17; arXiv:1811.07142v3, Section 3, Theorem 2 proof sketch and Figure 4, pp. 10–11.
