# Automatic presentations of pointed S5 states

Fix $Ag=\{a,b\}$ and two propositions $H,p$. An automatic presentation of an S5 state $S=(W,(R_a,R_b),V,w_0)$ consists of five finite automata and a word $u_0$. All world names use the same finite alphabet $\Sigma$.

- The domain automaton accepts a language $D\subseteq\Sigma^*$ of names for the worlds. Write $w_u$ for the world named by $u\in D$. The distinguished name $u_0\in D$ designates $w_0$, so $D$ is nonempty.
- For $x\in\{a,b\}$, a synchronous two-tape automaton accepts a pair of names $u,v\in D$ exactly when $w_u R_x w_v$. Each $R_x$ must be an equivalence relation.
- For $q\in\{H,p\}$, a one-tape automaton accepts precisely the names $u\in D$ with $q\in V(w_u)$.

The presentation may describe finitely or infinitely many worlds. Here the naming convention is that $u\mapsto w_u$ is a bijection onto $W$. The two-tape automata read convolutions as in an automatic structure: pad the shorter name on the right with a fresh symbol up to the length of the longer one and read pairs of symbols. Two empty names give the empty convolution.

**Input convention.** Number the letters from $0$ to $s-1$ for $s=|\Sigma|$, using $s$ for padding. Encode the tuple in the order $s$, domain, $R_a$, $R_b$, $H$, $p$, $u_0$. Each automaton is an encoded NFA: lists of initial states, final states, labelled transitions and empty moves, in that order. States are natural numbers. A labelled transition lists its source, letter (or ordered pair of letters) and target; an empty move lists its source and target. Write each number $n$ as $1^n0$, concatenate tuple fields, and prefix each list, including a word, by its length. Prefix the whole bit string by a single $1$ to read it as a binary natural number. These coding choices are conventions here, not part of the source's definition.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [Automatic structure](../../../TheoryOfComputation/undecidable-problems/automata-over-data-and-structures/isomorphism-of-automatic-structures/automatic-structure.md)
- [Encoded NFA](../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/encoded-nfa.md)

## Proof depends on

None.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat and François Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §2, Definition 1 (p. 4781), and §4, the presentation preceding Definition 7 (pp. 4783–4784), with the vocabulary of §4.2 (p. 4784).
