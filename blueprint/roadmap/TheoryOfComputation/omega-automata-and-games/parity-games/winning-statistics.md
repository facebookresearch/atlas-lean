# Winning Statistics

The data and defining laws of i-sequences and winning statistics.

An i-sequence (`iSequence`, pinned by `iSequence_law`) selects `2 ^ i` strictly increasing
visit times along a legal `PrefixPlay` (an order embedding `Fin (2 ^ i) ↪o π.times`), such
that between each successive pair the closed interval of visits has an attained maximum
priority of the player's parity (remainder `0` modulo two for Eve, `1` for Adam). This is the
`PrefixPlay` form of `G.IsISequence` (see `isISequence_iff_interval_sup` for the same
remainder idiom); it is stated directly because the arbitrary visit sets of a `PrefixPlay`
carry no `LocallyFiniteOrder` instance. Eve is `Player.even`; Adam is `Player.odd`.

Records (`G.WinRecord`) have slots `0, …, ℓ`, each holding `0` (empty) or a priority of the
game (`WinRecord.entry_valid`); `ℓ` is `recordTop`, the least index with `2 ^ ℓ > 2 * n`
(`level_spec`, from `recordTop_eq_iff` and the card hypothesis). The record starts empty
(`WinRecord.initial`); at a visit to a position of positive priority `b`, the largest eligible
slot `i` receives `b`, lower slots are cleared and higher slots kept (`WinRecord.update`,
`update_entry_of_eligible`): rule (a) applies when the slot is empty or holds the opponent's
parity, `b` has the player's parity, and every lower slot holds a positive priority of the
player's parity; rule (b) applies when the slot holds a positive priority below `b`. With no
eligible slot the record is unchanged, so it changes only if `b` has the player's parity or
exceeds a positive entry. The player is declared the winner once the top slot is nonzero
(`declared`, pinned by `declared_law` to `WinRecord.DeclaredWin`). Adam's laws are Eve's with
even and odd exchanged (the `Player` argument). Histories start from the initial record
(`history_zero`), process every visit in order while the top slot is empty (that is, while no
win is declared), and hold terminal records fixed (`history_step`).
