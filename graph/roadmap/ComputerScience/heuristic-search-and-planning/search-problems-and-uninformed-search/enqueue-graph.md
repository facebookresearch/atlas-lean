# Graph admission

With decidable state equality, an equal or worse arrival leaves both
lists unchanged. A new or strictly better arrival writes its table entry first; it keeps the
open list unchanged if closed with reopening disabled, and replaces any old open nodes for the
state by appending the child otherwise. The comparison is with the first matching table entry.
