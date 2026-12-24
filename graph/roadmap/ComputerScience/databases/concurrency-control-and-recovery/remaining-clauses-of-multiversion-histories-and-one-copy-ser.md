# Multiversion histories and one-copy serializability

This node extends the model of multiversion histories, in which a version function assigns to each read the write
whose version it returns (or the initial version), with the following definitions.

## Expansion

1. **Snapshot-isolation timestamps.** Specify transaction start and commit times in the snapshot-isolation model, separately from the commit and abort events of a general multiversion history.
2. **Comparison with the monoversion image.** Distinguish one-copy serializability from view serializability of the monoversion image. Erasing version labels can change the producing write associated with a read of an older version, and view equivalence also compares final writes.
3. **Single-version embedding.** Define the embedding that assigns each read to the latest preceding write of its item, using the initial version if there is no such write. Show that view serializability implies one-copy serializability of the embedding, but not conversely: with the initial version of $x$ understood, $r_1[x]\,w_2[x]\,w_1[x]\,c_1\,c_2$ has a one-copy serializable embedding witnessed by $T_1$ before $T_2$, but is not view serializable. Show that the two criteria coincide on embedded histories if the serial witness must also preserve the last writer of each written item.

## Depends on

- [Multiversion histories with commit and abort events](multiversion-history-with-terminal-events.md)
- [Monoversion image of a multiversion history](monoversion-image.md)
- [One-copy serializability of multiversion histories](one-copy-serializability.md)

## Proof depends on

- [Serial single-version witnesses for one-copy serializability](one-copy-serializability-single-version.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition), Section 5.2: multiversion histories and translation functions (p. 147), equivalence by reads-from with final writes dropped and Proposition 5.1 (p. 148), one-copy serial and 1SR histories and Theorem 5.3 (p. 150). <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf>
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil and D. Shasha, *Making snapshot isolation serializable*, ACM TODS 30(2), 2005, Section 1.1 (versioned histories, pp. 494–495). <https://cs.nyu.edu/~shasha/papers/serializablesnap>
- A Critique of ANSI SQL Isolation Levels (Berenson, Bernstein, Gray, Melton, O'Neil, O'Neil), SIGMOD 1995, Section 4.2 (snapshot isolation with start and commit timestamps). <https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf>
