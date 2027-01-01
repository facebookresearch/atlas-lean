# Replaying retroactive update histories

Fix a type of timestamps with an oriented, transitive comparison (exchanging the two timestamps
reverses the result) whose equality agrees with equality of timestamps. A history is a finite tree
map from distinct timestamps to updates. Start replay at a given initial state and apply the
updates in increasing timestamp order. The state-transition function either returns a new state or
reports failure if an update is illegal in its input state. A full replay uses every entry. A
replay through a specified timestamp skips exactly those entries whose timestamp is greater than
the cutoff. Any illegal update that is replayed stops the replay.

The reference interpreter executes a [well-typed retroactive request](partially-and-fully-retroactive-data-structures.md)
against a history, returning either failure or a pair of a history and a response:

- **Insert an update:** the timestamp must be vacant and the entire history after insertion
  must replay successfully. Return the edited history and the unit response.
- **Delete an update:** the timestamp must be occupied and the entire history after deletion
  must replay successfully. Return the edited history and the unit response.
- **Query the present:** replay the whole history. Return the input history and the result of
  applying the query function to the replayed state.
- **Query at a timestamp:** replay through the cutoff, including an update at that timestamp
  if present. Return the input history and the result of applying the query function to the
  resulting state. This request is available only in the full interface.

A request fails if its stated timestamp test or its replay fails. No legality assumption is
made on the input history. An edit tests the *edited* history, so removing an illegal update
can repair a history, and an update later than a historical query's cutoff cannot make that
query fail. Each edit replays the entire edited timeline, including all later updates. This
is reference semantics; it gives no running-time guarantee for a retroactive data structure.

## Related topics

- [Specification of the reference machine on legal histories](run-spec.md)
- [Priority-queue histories and bridges](retroactive-priority-queue-history.md)
- [Rollback and replay for RAM histories](rollback-and-replay-for-ram-histories.md)

## Sources

- E. D. Demaine, J. Iacono and S. Langerman, [Retroactive data structures](https://doi.org/10.1145/1240233.1240236),
  *ACM Transactions on Algorithms* 3(2), Article 13, 2007, §§2.1–2.4, for the interface and
  valid-history model. Their model assumes valid edits; the interpreter instead checks the
  edited history. [Authors' copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf).
