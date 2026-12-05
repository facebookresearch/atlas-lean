# Missing `start` mid-stream

When the prefix leaves the parser outside a body (before
any frame, after an accepted frame, or after a failure), a nonempty continuation without a
`start` is rejected: its bits and `endTok`s belong to no frame.
