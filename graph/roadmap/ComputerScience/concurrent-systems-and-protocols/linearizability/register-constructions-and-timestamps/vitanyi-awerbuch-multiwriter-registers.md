# Vitányi–Awerbuch multi-writer atomic registers from single-writer single-reader registers with unbounded tags

An atomic multivalued register that all $n$ processes can read and write has a wait-free implementation from $n^2$ atomic single-writer single-reader registers holding unbounded tags; the paper's bounded-tag construction was later shown by its authors to be incorrect.

**Theorem (Vitányi and Awerbuch, 1986).** Let processes $1, \dots, n$ share $n^2$ atomic multivalued registers $R_{i,j}$, $1 \le i,j \le n$, where $R_{i,j}$ is written only by process $i$ and read only by process $j$, and holds a value together with a tag in $\mathbb{N} \times \{1, \dots, n\}$, tags being compared lexicographically. Initially every $R_{i,j}$ holds the same default value $v_0$ with the sentinel tag $(0, 0)$, which is smaller than every tag created by an operation, so all initial copies agree. The operations of each process are sequential, and tags are unbounded, so a component register stores an unbounded natural number. The diagonal registers $R_{i,i}$ are included: process $i$ writes and reads its own register $R_{i,i}$ like any other. To perform a Read or a Write, process $i$ first reads $R_{1,i}, \dots, R_{n,i}$ (in any order) and determines the lexicographically largest tag $(t_{\max}, m)$ among them and the value $v_m$ stored with it; it then writes to each of $R_{i,1}, \dots, R_{i,n}$ (in any order) the tag $(t_{\max}+1, i)$ with the new value, for a Write, or the tag $(t_{\max}, m)$ with the value $v_m$, for a Read, which then returns $v_m$. Every Write creates a tag not created by any other Write (two Writes of different processes differ in the second component, and a later Write of process $i$ reads $R_{i,i}$ and so draws a larger first component), so the Write whose value a Read returns is identified by the tag the Read returns, not by its value, which several Writes may share; a Read returning the sentinel tag returns the initial value. Then the resulting object is an atomic $n$-reader $n$-writer register with initial value $v_0$, and each of its operations completes after $n$ reads and $n$ writes of component registers, regardless of the other processes.

## Expansion

Atomicity is proved with the paper's criteria for an *atomic run*: given start and finish times of all high-level operations and the reading map sending each Read to the Write whose tag it returns (or to the initial write for the sentinel tag), a run is atomic if some serial shrinking map, which moves each operation to a single point inside its interval, is consistent with the reading map. Lemma 1 gives sufficient conditions on a run (with a polling map recording which Writes each Read saw) for such a shrinking map to exist; Lemma 2 checks these conditions for the unbounded-tag protocol, using that a Write that starts after another Write finishes draws a higher tag, that a Read writes back the maximal tag it saw before returning, so later Reads see a tag at least as large, and that the reading map is defined through tags, which makes it well defined even when values repeat. Common initialization is needed: if initial copies carried different values with equal tags, two Reads with no intervening Write could return different values.

The paper's second construction (the Struldbrugg protocol), from atomic single-writer $n$-reader registers with bounded tags, is not atomic: the authors' erratum gives a counterexample and shows that its reader selection rule guarantees only regularity, so that construction is not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Atomic runs, serial shrinking maps and reading maps in the global-time model
- Lexicographic tags and the monotonicity properties of tags written by Reads and Writes
- Wait-freedom of the protocol, since each operation performs a fixed number of component accesses

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)

## Sources

- Paul M. B. Vitányi and Baruch Awerbuch, "Atomic shared register access by asynchronous hardware", *27th Annual Symposium on Foundations of Computer Science (FOCS 1986)*, 1986, pp. 233–243, [https://doi.org/10.1109/sfcs.1986.11](https://doi.org/10.1109/sfcs.1986.11) (first solution, Section 3).
- Paul M. B. Vitányi and Baruch Awerbuch, "Atomic shared register access by asynchronous hardware (detailed abstract)", Centre for Mathematics and Computer Science (CWI) Report CS-R8628, 1986, [https://ir.cwi.nl/pub/6227/6227D.pdf](https://ir.cwi.nl/pub/6227/6227D.pdf) (Section 2, definitions; Section 3, first solution; Lemmas 1 and 2; Theorem 3).
- Paul M. B. Vitányi and Baruch Awerbuch, "Errata to 'Atomic shared register access by asynchronous hardware,' FOCS '86", *28th Annual Symposium on Foundations of Computer Science (FOCS 1987)*, 1987, p. 487, [https://doi.org/10.1109/sfcs.1987.23](https://doi.org/10.1109/sfcs.1987.23) (counterexample to the bounded-tag Struldbrugg protocol).
