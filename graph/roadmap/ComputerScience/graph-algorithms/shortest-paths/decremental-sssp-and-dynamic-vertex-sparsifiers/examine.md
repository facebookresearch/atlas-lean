# Examine

Examine the first pending vertex: its level becomes `updatedLevel`, its parent is any one
satisfying `ParentAt`, every other vertex keeps its level and parent, and its neighbours are
appended at the end of the pending list exactly when its level increased.
