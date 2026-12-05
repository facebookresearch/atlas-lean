# Self-framing with implicit dynamic frames

A heap assertion is semantically self-framing when a change to values outside its currently permitted locations cannot turn a satisfied assertion into a false one, with the environment and permissions held fixed.

## Idea

A field can have a value even if the current assertion owns no permission to read it. The claim `x.f = 5` by itself can then be invalidated by changing an unowned cell. Requiring positive permission for the same cell protects the observation; it need not grant permission to write.

## Statements

- [Semantic self-framing of a heap assertion](self-framing.md)
- [Total heaps, permission masks and restriction](permission-masks.md)
- [Fractional points-to separates accessibility from the field value](points-to.md)
- [Total and partial heaps agree on the positive fractional assertion fragment](correspondence.md)
