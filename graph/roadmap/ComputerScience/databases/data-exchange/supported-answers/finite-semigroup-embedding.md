# Undecidability of extending a partial multiplication table to a finite semigroup

Given a finite set $A$ and a partial function $f:A\times A\rightharpoonup A$, there is no algorithm that always decides whether there exist a finite set $B\supseteq A$ and a total associative operation $g:B\times B\to B$ such that $g(a,b)=f(a,b)$ for every pair on which $f$ is defined. The extension asks for an entire [semigroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L149 "Semigroup") table, but permits new elements; it is not the problem of filling in entries on $A$ alone.

## Depends on

- [Semigroups and semigroup presentations](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the uniform word problem for finite semigroups](../../../../GroupTheory/semigroups-and-monoids/algorithmic-problems-for-finite-semigroups/uniform-word-problem-for-finite-semigroups.md)

## Expansion

Add a proof-prerequisite page for the finite partial-algebra embedding criterion connecting a decision procedure for extension of partial multiplication tables to a decision procedure for the finite-semigroup uniform word problem. Link its finite-semigroup specialization here.

## Sources

- A. Hernich, L. Libkin and N. Schweikardt, “Closed World Data Exchange,” *ACM Transactions on Database Systems* **36** (2011), Article 14, §4.2, displayed problem EMB and the paragraph following it ([open author version](https://www.pure.ed.ac.uk/ws/files/17831502/Hernich_Libkin_ET_AL_2011_Closed_World_Data_Exchange.pdf)). The authors attribute this formulation to P. G. Kolaitis, J. Panttaja and W.-C. Tan, “The Complexity of Data Exchange,” *PODS 2006*, pp. 30–39.
- M. Arenas, G. Diéguez and J. Pérez, [“Bidirectional Constraints for Exchanging Data: Beyond Monotone Queries”](https://ijcai.org/proceedings/2015/0382.pdf), *IJCAI 2015*, p. 2703, discussion of the embedding problem citing Evans and Gurevich.
- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §4, p. 259, definition of EMB in the proof of Theorem 6.
