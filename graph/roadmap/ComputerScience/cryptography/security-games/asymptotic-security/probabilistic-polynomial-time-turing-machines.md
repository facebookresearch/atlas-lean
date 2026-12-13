# Probabilistic polynomial-time Turing machines

A **uniform probabilistic polynomial-time** (PPT) Turing machine is a single [finite random-tape machine](random-tape-tm.md) $M$ for which there is a polynomial $q$ with natural-number coefficients such that, for every finite binary input $x$, the empty word included, and **every** random tape $r : \mathbb{Z} \to \{0,1\}$, the run of $M$ on $x$ with tape $r$ has halted after $q(|x|)$ transitions. Besides its read-only binary input, $M$ has finitely many initially blank binary work tapes, a write-only binary output and the read-only tape $r$, whose head starts at cell zero; its finite transition table reads only the current state and the scanned symbols. The same machine and the same polynomial serve every input length, and the bound holds for every random tape, not in expectation or almost surely.

## Remarks

The source's claims beyond the statement above. Definition 23.4 (p. 23) specifies [the law of the random tape](tape-law.md). For a fixed input, the machine's output is a random variable whose distribution comes from the choice of tape (p. 24, around Definition 24.6).

The formula for [output probabilities at any valid time bound](output-law-apply.md) is derived here.

## Sources

- R. Pass and A. shelat, [*A Course in Cryptography*](https://www.cs.cornell.edu/courses/cs4830/2010fa/lecnotes.pdf), Cornell University, 2010, §2.1.2, Definition 23.4 (randomized algorithm, p. 23) and Definition 23.5 (running time, pp. 23–24); §2.1.3, Definition 26.8 (non-uniform PPT, p. 26), whose machine may vary with the input length. Definition 23.5 bounds the running time by $n^c$ for a constant $c$; the statement above allows any polynomial with natural-number coefficients.
