# Probabilistic polynomial-time Turing machines

A **uniform probabilistic polynomial-time** (PPT) Turing machine is a single [finite random-tape machine](random-tape-tm.md) $M$ for which there is a polynomial $q$ with natural-number coefficients such that, for every finite binary input $x$, the empty word included, and **every** random tape $r : \mathbb{Z} \to \{0,1\}$, the run of $M$ on $x$ with tape $r$ has halted after $q(|x|)$ transitions. Besides its read-only binary input, $M$ has finitely many initially blank binary work tapes, a write-only binary output and the read-only tape $r$, whose head starts at cell zero; its finite transition table reads only the current state and the scanned symbols. The same machine and the same polynomial serve every input length, and the bound holds for every random tape, not in expectation or almost surely.

## Remarks

The source's claims beyond the statement above. "Each bit of the random tape is uniformly and independently chosen" (Definition 23.4, p. 23): [the law of the random tape](tape-law.md) states this. "In particular, once an algorithm has a random tape, its output becomes a distribution over some set" (p. 24): [output probabilities at any valid time bound](output-law-apply.md) describes that distribution.

## Expansion

Derived here, not stated by the cited sources: Definition 23.5 of the cited notes bounds the running time by $T(n) = n^c$ for a constant $c$. Read literally, that bound allows at most one transition on inputs of length at most one, and none on the empty input when $c \ge 1$; the polynomial $q$ above may have a constant term, which pays for transitions on these shortest inputs. Once $r$ is fixed, [the run is deterministic](run-eq-iterate.md), and since a halted configuration stays fixed, reading the output after any valid worst-case time bound, polynomial or not, gives the same output distribution.

## Sources

- R. Pass and A. shelat, [*A Course in Cryptography*](https://www.cs.cornell.edu/courses/cs4830/2010fa/lecnotes.pdf), Cornell University, 2010, §2.1.2, Definition 23.4 (randomized algorithm, p. 23) and Definition 23.5 (running time, pp. 23–24); §2.1.3, Definition 26.8 (non-uniform PPT, p. 26), whose machine may vary with the input length.
