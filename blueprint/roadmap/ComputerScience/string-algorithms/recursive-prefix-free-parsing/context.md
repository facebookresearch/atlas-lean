# Context

For a width `w` and a text position `j`, scan the actual context starting at `w+j` in the
doubly padded text. For `j ≤ |t|` and `w > 1`, this is the proper phrase suffix after the
predecessor at `w-1+j`, together with all full phrases beginning at its final trigger. Positions
past the text are totalized to the terminal context, not counted as rows.
