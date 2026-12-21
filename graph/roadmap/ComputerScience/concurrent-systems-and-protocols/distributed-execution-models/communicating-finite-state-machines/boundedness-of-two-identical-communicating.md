# Boundedness of two identical communicating finite-state machines is undecidable

Two copies of one finite-state machine communicate through two perfect unbounded FIFO channels, one in each direction. For initial machines (defined below), neither finiteness of the set of reachable configurations nor finiteness of the tree of executions is decidable, even when the copies start at their common designated state with both channels empty.

**Machines.** A machine $M=(n,k,s,T)$ has $n$ states and $k$ message symbols, each numbered from zero, a designated state $s$ and a finite list $T$ of transitions $(p,(b,a),q)$. Here $p,q$ are states, $a$ is a symbol and $b$ is a bit: $1$ sends $a$ and $0$ receives it. Repeated entries do not change the transition relation. All numbers are natural numbers. The machine is *initial* if $s$ and all entries of $T$ are in range and every state reachable from $s$ by zero or more local transitions can return to $s$ by **one or more** local transitions. This includes $s$ itself, so an empty table cannot qualify. Local reachability ignores channel contents.

**Executions.** A valid configuration $c=(p_1,p_2,u,v)$ consists of two in-range states and two finite words over the message alphabet, from copy 1 to copy 2 and from copy 2 to copy 1 respectively. In one step either copy follows a transition in $T$, changing its state from $p$ to $q$. A send appends $a$ to its outgoing word. A receive requires $a$ at the head of its incoming word and removes that head. The other copy's state and the other word do not change.

The reachability set contains exactly the configurations reached from $c$ in zero or more steps. A node of the reachability tree is a finite list of successive configurations after $c$, with each step legal. The empty list is the root. Different histories ending at the same configuration remain distinct nodes.

**Undecidability.** In each of the following cases no multi-stack Turing machine decides finiteness of the reachability set (boundedness), and none decides finiteness of the reachability tree (see [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)):

1. The input is a pair $(M,c)$ with $M$ initial and $c$ any valid configuration for $M$.
2. The input is an initial machine $M$ alone. The starting configuration is $(s,s,\varepsilon,\varepsilon)$, where $\varepsilon$ is the empty word.

**Input convention.** A natural number codes itself. Pair two codes $x,y$ by $y^2+x$ if $x<y$ and $x^2+x+y$ otherwise. Tuples associate to the right, keeping the indicated inner pair in each transition. The empty list has code zero; a nonempty list has code one plus the pairing of its head and tail codes. A decider must compute a total function on natural numbers, with input and output in binary, least significant bit first and zero represented by the empty word. On valid inputs it must output $1$ exactly for a yes answer. Its values on other codes are unrestricted.

## Remarks

The source's claims beyond the statement above. Finkel and McKenzie construct the machines from cycles through the designated state (§3.1). In the empty-channel case they add two initialization cycles to each copy (§4). They credit Brand and Zafiropulo for the earlier simulation using two machines that need not be identical (§§1, 3.1).

## Informally uses

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Alain Finkel and Pierre McKenzie, [*Verifying identical communicating processes is undecidable*](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/FMK-TCS97.pdf), authors' copy dated 8 August 1995: §2.1 (machines, steps and the two problems), Theorem 3.9 (arbitrary starting configuration) and Theorem 4.2 (common start and empty channels); §§1, 3.1 and 4 for the remarks. Published in *Theoretical Computer Science* 174(1–2), 1997, pp. 217–230, [doi:10.1016/S0304-3975(96)00026-6](https://doi.org/10.1016/S0304-3975(96)00026-6) (not read; unverified).
- The numerical representation and validity convention are those of the linked statement, not assumptions on the paper's machines. See Mathlib's [pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L37-L38), [list codes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/List.lean#L43-L46) and [binary words](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Encoding.lean#L80-L93).
