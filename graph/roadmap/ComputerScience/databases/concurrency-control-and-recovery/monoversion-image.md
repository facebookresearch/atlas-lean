# Monoversion image of a multiversion history

The monoversion image of a multiversion history retains its operation occurrences, transaction identities, and order, but replaces every version label by its underlying data item. In particular, $w_i[x_i]$ becomes $w_i[x]$, and $r_j[x_i]$ becomes $r_j[x]$. Commit and abort events are unchanged. The resulting ordered collection of operations does not record which version a read selected.

## Depends on

- [Multiversion histories with commit and abort events](multiversion-history-with-terminal-events.md)

## Proof depends on

None.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, Concurrency Control and Recovery in Database Systems, Addison-Wesley (1987), authors' free edition, Section 5.1, p. 145, construction of the single-version example; Section 5.2, p. 149, operation correspondence, and p. 150, forward proof of Theorem 5.3. https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf
