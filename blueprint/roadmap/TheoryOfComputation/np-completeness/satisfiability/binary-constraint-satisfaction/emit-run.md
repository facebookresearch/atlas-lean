# Emitting a frame

At a label running `emitFrame a b`, the machine pushes the frame of
all of $a$ onto $b$, reversed, in exactly $|a| + 1$ steps, emptying $a$ and keeping every other
stack.
